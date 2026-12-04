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
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.CodecsProst9
import LibsignalBinary.Proofs.Protocol.CoreVerify3
import LibsignalBinary.Proofs.Protocol.CoreVerify3b
import LibsignalBinary.Proofs.Protocol.CoreVerify4a
import LibsignalBinary.Proofs.Protocol.PoolAlloc4e
import LibsignalBinary.Proofs.Protocol.PoolAlloc4e5
import LibsignalBinary.Proofs.Protocol.PoolAlloc4f

/-!
# Pooled `P002` `IdentityKeyPair::try_from` Loop & Top-Level Contracts (`Protocol.PoolAlloc4f4`)

Self-contained pooled decode loop (`+0x05c..+0x134`) and top-level `0-sorry` `AbiCallOk` contracts
for `P002` (`IdentityKeyPair::try_from`) at `KEY_CODEC_POOL_PHYS` (`32 MiB`) and
`KEY_CODEC_POOL_SLOTS` (`2,048` slots).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc4f4

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk AbiSpec CalleeSavedPreserved Dfrac Entails GName MachineRegs Reaches
  SepPersistent SepProp StackBelow
  ptsTo ptsToU64 ptsToUninit regsOwn sepExists sepExists_elim
  ptsToUninit_add pure_sepConj_elim_left pure_sepConj_intro_left sepConj_mono_right
)
open Carbon.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (
  MallocngIface MallocngPlacement mkMallocngIfaceGib2 MallocngBlock MallocngHeapPAt Gib2IfacePred
  mkMallocngIfaceGib2_mallocStackNeed mkMallocngIfaceGib2_reallocStackNeed
  mkMallocngIfaceGib2_freeStackNeed
)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeKey decodeVarint mergeBytes recursionLimit skipField
)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open CryptoVerification.RecordCodecs (IdentityKeyPairStructure decodeFieldsLoop skipUnknown)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule WireLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Varint (decodeVarintSlowAtom spqrDecodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCodecsCtx ProtocolCoreCtx ProtocolPlacementCore maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProstDecodeErrorBoxOwn ProstDecodeErrorInnerOwn RustVecU8Own speTagBaseWord
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  DecodeVarintSlowPost MaxLogOffCtx ProtocolExtWire SliceRefOwn
  decodeVarintSlowCallSpec_frameX16 decodeVarintSlowCallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn ProstDecodeErr0Own prostDecodeErr0Own_peek_nz
  decodeVarintSliceSpec_frameX16 decodeVarintSliceSpec_frameX30
  prostSkipFieldSpec_frameX16 prostSkipFieldSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsProst9 (mallocSlotsCost_le_32)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (FILE_CAP)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey2 (
  bv64_ofNat_sub cursor_advance_bound cursor_chain_ptr
  decodeLoop_step_key_none decodeLoop_step_key_some
  decodeVarintAux_suffix decodeVarint_cons_bit7_false
  decodeVarint_none_of_varintSlow_none drop_chain
  ikp_mergeField_some_suffix key_and7_toNat lsr_w_3_toNat
  mergeBytes_some_suffix prostDecodeErr0Own_to_box4 prostDecodeErrInner_to_box4
  prostDecodeSubStack prostDecodeSubStack_bounds prostKindNonOwning_of_word
  ptsToU64_pair_eq ptsTo_split_at_drop ptsTo_split_last_at_m1
  signExtend32_ze64_bit31 signExtend64_bit63 skipField_some_suffix
  suffix_of_drop_k varintSlow_some_iff wireType_ofNat_of_ge6 wireType_ofNat_of_lt6
  lsr32_bne_zero_iff bv32_eq_ofNat_iff trunc32_ze64 ubfm64_lsr32_eq ubfm32_lsr3_eq
  decodeKey_of_ge32 decodeKey_of_wt_none decodeKey_of_tag0 decodeKey_of_valid
)
open LibsignalBinary.Proofs.Protocol.CoreVerify3a (
  IdentityKeyPairResultOwn IdkpFieldsStackOwn IdkpPost IdkpSavedArea
  IdkpSavedRegsLoop IdkpSavedRegsX24
  identityKeyPairTryFromAtom identityKeyPairTryFromSym identityKeyPairTryFromSpec
  idkpSavedRegsLoop_after_call idkpSavedRegsLoop_step idkpSavedRegsX24_step
  idkp_off_eq idkp_reaches_forget idkp_sub224_align16 idkp_sub224_bound
  idkp_uninit_split ofNat64_eq_zero_iff reaches_perm_from_2nd tryFromIdentityKeyPair
)
open LibsignalBinary.Proofs.Protocol.CoreVerify3 (idkp_empty_at_144 idkp_loop_exit_at_2b8)
open LibsignalBinary.Proofs.Protocol.CoreVerify3b (
  idkp_err_at_25c idkp_from_at_230 idkp_from_at_23c idkp_from_at_248
  idkp_push_tag1_at_344 idkp_push_tag2_at_368
)
open LibsignalBinary.Proofs.Protocol.CoreVerify4a (
  wt_ofNat64_trunc8 tag_ze64_trunc32 idkp_err_of_decode_none
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4a (KEY_CODEC_POOL_PHYS KEY_CODEC_POOL_SLOTS)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4e (
  RustVecU8CapOwn rustVecU8CapOwn_to_own pack_rustVecU8CapOwn
  prostBytesMergeDeserSubStack BytesMergeDeserBudgetOk m72_phys_eq
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4e5 (
  prostBytesMergeVecDeserSpec_frameX16 prostBytesMergeVecDeserSpec_frameX30
  prost_bytes_merge_vec_deser_atom_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4f (
  mergeBytes_some_len_add deserGuardHeap_ok deserGuardHeap_err
  decode_varint_slice_deser_ok prost_skip_field_deser_ok decode_varint_slow_deser_ok
  Deser2State enter_deser2
)

attribute [local simp]
  prostBytesMergeVecDeserSpec_frameX16 prostBytesMergeVecDeserSpec_frameX30
  prostSkipFieldSpec_frameX16 prostSkipFieldSpec_frameX30
  decodeVarintSliceSpec_frameX16 decodeVarintSliceSpec_frameX30
  decodeVarintSlowCallSpec_frameX16 decodeVarintSlowCallSpec_frameX30

attribute [local irreducible]
  prostDecodeSubStack decodeFieldsLoop RustVecU8Own IdentityKeyPairResultOwn
  ProstDecodeErr0Own ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn

private def callRetRegs {r1 r2 : MachineRegs} (_ : CalleeSavedPreserved r1 r2) : MachineRegs := r2

/-! ## 1. Pooled `P002` Loop Environment & Shared Helpers -/

private structure IdkpPoolEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] where
  hplM : MallocngPlacement pl
  muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl
  auxvPtr : BitVec 64
  pairs : List (BitVec 64 × BitVec 64)
  randPtr : BitVec 64
  rand16 : List (BitVec 8)
  secureByte : BitVec 8
  γ : GName
  slicePtr : BitVec 64
  dqSlice : Dfrac
  bs : List (BitVec 8)
  physMin : Nat
  slotsMin : Nat
  stackCap : Nat
  rb : MachineRegs
  hsp : rb.sp.toNat % 16 = 0
  hsp_cap : stackCap ≤ rb.sp.toNat
  hstack_sub : 224 + prostDecodeSubStack
    (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) ≤ stackCap
  hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64
  hs_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64
  hbs_cap : bs.length ≤ FILE_CAP
  hpl : ProtocolPlacementCore pl
  halloc : ctx ⊢ ProtocolAllocDropCtx pl
  hcore : ctx ⊢ ProtocolCoreCtx pl
  hcodecs : ctx ⊢ ProtocolCodecsCtx pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx
  hlog : ctx ⊢ MaxLogOffCtx pl
  hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0
  hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64
  hwire : ProtocolExtWire onExit pl ctx
    (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ)
  hwireMod : WireSatisfiesModule pl
  hwireCtx : ctx ⊢ WireLoadedCtx pl
  hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl
  hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id
  hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none

private def IdkpFieldsCapOwn (γ : GName) (sp0 : BitVec 64)
    (s : Deser2State) (st : IdentityKeyPairStructure) : SepProp :=
  RustVecU8CapOwn (MallocngBlock γ) (sp0 + 48#64) .full s.c1 st.publicKey ∗
  RustVecU8CapOwn (MallocngBlock γ) (sp0 + 72#64) .full s.c2 st.privateKey

private theorem idkpFieldsCap_to_own (γ : GName) (sp0 : BitVec 64)
    (s : Deser2State) (st : IdentityKeyPairStructure) :
    IdkpFieldsCapOwn γ sp0 s st ⊢ IdkpFieldsStackOwn (MallocngBlock γ) sp0 st :=
  Carbon.sepConj_mono rustVecU8CapOwn_to_own rustVecU8CapOwn_to_own

private theorem idkp_uninit48_split (sp0 : BitVec 64) (hbd : sp0.toNat + 224 ≤ 2 ^ 64) :
    ptsToUninit sp0 48 =
      (ptsToUninit sp0 32 ∗ ptsToUninit (sp0 + 32#64) 8 ∗ ptsToUninit (sp0 + 40#64) 8) := by
  have h0 : ptsToUninit sp0 48 = ptsToUninit (sp0 + 0#64) (48 - 0) := by rw [BitVec.add_zero]
  rw [h0, idkp_uninit_split sp0 0 32 48 (by omega) (by omega),
    idkp_uninit_split sp0 32 8 48 (by omega) (by omega), BitVec.add_zero]

private theorem sp0_off_bd {sp0 : BitVec 64} {off sz : Nat}
    (hbd : sp0.toNat + 224 ≤ 2 ^ 64) (hle : off + sz ≤ 224) (hpos : 1 ≤ sz := by decide) :
    (sp0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : sp0.toNat + off < 2 ^ 64)]; omega

private theorem idkp_regs_loop {rb r : MachineRegs} (hs : IdkpSavedRegsLoop rb r) :
    r = { r with
      x19 := rb.x8, x21 := (rb.sp - 224#64) + 48#64, x24 := speTagBaseWord + 9#64,
      x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } := by
  rcases hs with ⟨h21, h24, hsp, h29, h19, _⟩; cases r; dsimp at *; subst h21 h24 hsp h29 h19; rfl

private theorem idkp_regs_loop_x0 {rb r : MachineRegs} (hs : IdkpSavedRegsLoop rb r)
    {v0 : BitVec 64} (hx0 : r.x0 = v0) :
    r = { r with
      x0 := v0, x19 := rb.x8, x21 := (rb.sp - 224#64) + 48#64,
      x24 := speTagBaseWord + 9#64, x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } := by
  rcases hs with ⟨h21, h24, hsp, h29, h19, _⟩; cases r; dsimp at *; subst hx0 h21 h24 hsp h29 h19; rfl

private theorem idkp_cur_pack (sp0 dataPtr : BitVec 64) (xs : List (BitVec 8))
    (hc168 : (sp0 + 168#64).toNat + 8 ≤ 2 ^ 64) (hc32 : (sp0 + 32#64).toNat + 16 ≤ 2 ^ 64)
    (hcData : dataPtr.toNat + xs.length ≤ 2 ^ 64) :
    (ptsTo (sp0 + 168#64) .full (leBytes64 (sp0 + 32#64)) ∗
     ptsTo (sp0 + 32#64) .full (leBytes64 dataPtr) ∗
     ptsTo (sp0 + 40#64) .full (leBytes64 (BitVec.ofNat 64 xs.length))) ⊢
    ProstBufCursorOwn (sp0 + 168#64) (sp0 + 32#64) dataPtr xs := by
  unfold ProstBufCursorOwn
  rw [show (sp0 + 32#64) + 8#64 = sp0 + 40#64 by bv_omega]
  exact pure_sepConj_intro_left ⟨hc168, hc32, hcData⟩ Entails.rfl

private theorem idkp_forget_cur3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest R : SepProp} {r : MachineRegs} (sp0 pVal lenVal : BitVec 64)
    {post : BitVec 64 → SepProp} (hbd : sp0.toNat + 224 ≤ 2 ^ 64)
    (hperm : rest ⊢ ptsToUninit sp0 32 ∗
      ptsTo (sp0 + 168#64) .full (leBytes64 (sp0 + 32#64)) ∗
      ptsTo (sp0 + 32#64) .full (leBytes64 pVal) ∗
      ptsTo (sp0 + 40#64) .full (leBytes64 lenVal) ∗ R)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit sp0 48 ∗ ptsToUninit (sp0 + 168#64) 8 ∗ R)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hperm)) ?_
  refine idkp_reaches_forget (sp0 + 168#64) (leBytes64 (sp0 + 32#64)) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine idkp_reaches_forget (sp0 + 32#64) (leBytes64 pVal) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine idkp_reaches_forget (sp0 + 40#64) (leBytes64 lenVal) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  apply reaches_perm_from_2nd hk; rw [idkp_uninit48_split sp0 hbd]; sep_frame

section PoolLoop

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

private abbrev IdkpPoolEnv.m (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx) :
    MallocngIface onExit pl :=
  mkMallocngIfaceGib2 E.hplM E.muslDeps E.auxvPtr E.pairs E.randPtr E.rand16 E.secureByte E.γ

private abbrev IdkpPoolEnv.post (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx) :=
  IdkpPost E.m E.rb.x8 E.slicePtr E.dqSlice E.bs (tryFromIdentityKeyPair E.bs)
    E.physMin E.slotsMin E.stackCap E.rb

private theorem IdkpPoolEnv.post_err (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx)
    (h : IdentityKeyPairStructure.decode E.bs = none) :
    E.post = IdkpPost E.m E.rb.x8 E.slicePtr E.dqSlice E.bs (.error .invalidProtobufEncoding)
      E.physMin E.slotsMin E.stackCap E.rb := by
  dsimp only [IdkpPoolEnv.post]; rw [idkp_err_of_decode_none h]

private theorem IdkpPoolEnv.m_block (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx) :
    E.m.Block = MallocngBlock E.γ := rfl
private theorem IdkpPoolEnv.m_heap (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx) :
    E.m.Heap = MallocngHeapPAt .gib2 Gib2IfacePred E.γ pl := rfl

private theorem IdkpPoolEnv.hcode (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx) :
    ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
  Entails.trans E.hcore (by unfold ProtocolCoreCtx; sep_cancel)

private theorem IdkpPoolEnv.hsp224_al (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx) :
    (E.rb.sp - 224#64).toNat % 16 = 0 :=
  idkp_sub224_align16 E.rb (E.stackCap - 224) E.hsp (by have := E.hsp_cap; have := E.hstack_sub; omega)

private theorem IdkpPoolEnv.hsp224_bd (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx) :
    (E.rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 :=
  idkp_sub224_bound E.rb (E.stackCap - 224) (by have := E.hsp_cap; have := E.hstack_sub; omega)

private theorem IdkpPoolEnv.hbm_st (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx) :
    224 + prostBytesMergeDeserSubStack ≤ E.stackCap - 224 := by
  have h0 : 224 + prostBytesMergeDeserSubStack ≤ prostDecodeSubStack E.m := by
    unfold prostDecodeSubStack prostBytesMergeDeserSubStack
    rw [mkMallocngIfaceGib2_mallocStackNeed, mkMallocngIfaceGib2_reallocStackNeed,
        mkMallocngIfaceGib2_freeStackNeed]; decide
  have hst := E.hstack_sub; change 224 + prostDecodeSubStack E.m ≤ E.stackCap at hst; omega

private theorem IdkpPoolEnv.hsub_st (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx) :
    80 + 32 + 4880 ≤ E.stackCap - 224 ∧
    96 * (100 + 1) + 192 + 4880 ≤ E.stackCap - 224 ∧
    96 + 4880 ≤ E.stackCap - 224 := by
  have hb := prostDecodeSubStack_bounds E.m
  rw [mkMallocngIfaceGib2_mallocStackNeed] at hb
  have hst := E.hstack_sub; change 224 + prostDecodeSubStack E.m ≤ E.stackCap at hst
  exact ⟨by omega, by omega, by omega⟩

private abbrev IdkpPoolEnv.bm_ok (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx)
    (wt : WireType) (vecPtr restPtr : BitVec 64)
    (oldBs rest : List (BitVec 8)) (oldCap : Nat) (s : Deser2State) :=
  prost_bytes_merge_vec_deser_atom_ok E.hplM E.muslDeps E.auxvPtr E.pairs E.randPtr
    E.rand16 E.secureByte E.γ wt vecPtr (E.rb.sp - 224#64 + 168#64) (E.rb.sp - 224#64 + 32#64)
    restPtr E.dqSlice oldBs rest oldCap s.gid0 60 1900096 1108 (E.physMin + 4081344) (E.slotsMin + 300)
    s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc
    E.hpl E.hcodecs E.halloc E.hrt E.hm E.hwire E.hwireMod E.hwireCtx E.hslowCode E.hslowSym E.hslowVen

private abbrev IdkpPoolEnv.skip_ok (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx)
    (wt : WireType) (tag32 : BitVec 32) (restPtr : BitVec 64)
    (rest : List (BitVec 8)) (s : Deser2State) :=
  prost_skip_field_deser_ok E.hplM E.muslDeps E.auxvPtr E.pairs E.randPtr E.rand16
    E.secureByte E.γ s.gid0 60 1900096 1108 (E.physMin + 4081344) (E.slotsMin + 300)
    s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc
    wt tag32 100 (E.rb.sp - 224#64 + 168#64) (E.rb.sp - 224#64 + 32#64) restPtr E.dqSlice rest
    (by omega) (by omega) E.hpl E.hcodecs E.halloc E.hrt E.hm E.hwire E.hwireMod E.hwireCtx
    E.hslowCode E.hslowSym E.hslowVen

private abbrev IdkpPoolEnv.dvs_ok (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx)
    (curPtr : BitVec 64) (curBs : List (BitVec 8)) (s : Deser2State) :=
  decode_varint_slice_deser_ok E.hplM E.muslDeps E.auxvPtr E.pairs E.randPtr E.rand16
    E.secureByte E.γ s.gid0 60 1900096 1108 (E.physMin + 4081344) (E.slotsMin + 300)
    s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc
    (E.rb.sp - 224#64 + 96#64) curPtr E.dqSlice curBs (by omega) (by omega)
    E.hpl E.hcodecs E.halloc E.hrt E.hm E.hwire E.hwireMod E.hwireCtx E.hslowCode E.hslowSym E.hslowVen

private abbrev IdkpPoolEnv.slow_ok (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx)
    (curPtr : BitVec 64) (curBs : List (BitVec 8)) (s : Deser2State) :=
  decode_varint_slow_deser_ok E.hplM E.muslDeps E.auxvPtr E.pairs E.randPtr E.rand16
    E.secureByte E.γ s.gid0 60 1900096 1108 (E.physMin + 4081344) (E.slotsMin + 300)
    s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc
    (E.rb.sp - 224#64 + 168#64) (E.rb.sp - 224#64 + 32#64) curPtr .full E.dqSlice curBs
    (by omega) (by omega) E.hpl E.hcodecs E.halloc E.hrt E.hm E.hwire E.hwireMod E.hwireCtx
    E.hslowCode E.hslowSym E.hslowVen

private def IdkpLoopState (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx)
    (r : MachineRegs) (st : IdentityKeyPairStructure) (s : Deser2State)
    (curBs : List (BitVec 8)) : SepProp :=
  ctx ∗ regsOwn r ∗ IdkpSavedArea E.rb (E.stackCap - 224) ∗
    ptsToUninit (E.rb.sp - 224#64) 32 ∗
    ProstBufCursorOwn (E.rb.sp - 224#64 + 168#64) (E.rb.sp - 224#64 + 32#64)
      (E.slicePtr + BitVec.ofNat 64 (E.bs.length - curBs.length)) curBs ∗
    IdkpFieldsCapOwn E.γ (E.rb.sp - 224#64) s st ∗
    ptsToUninit (E.rb.sp - 224#64 + 96#64) 48 ∗
    ptsToUninit E.rb.x8 72 ∗
    ptsTo E.slicePtr E.dqSlice E.bs ∗
    s.Heap E.γ pl (E.physMin + 4081344) (E.slotsMin + 300)

private def IdkpDeserLoopIH (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx) (curLen : Nat) : Prop :=
  ∀ (nextBs : List (BitVec 8)) (r : MachineRegs) (st' : IdentityKeyPairStructure) (s : Deser2State),
    nextBs.length < curLen → 1 ≤ nextBs.length → nextBs.length ≤ E.bs.length →
    nextBs = E.bs.drop (E.bs.length - nextBs.length) →
    IdentityKeyPairStructure.decode E.bs =
      decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st' nextBs →
    s.Inv nextBs.length → IdkpSavedRegsLoop E.rb r →
    r.x23 = (E.rb.sp - 224#64) + 32#64 → r.x22 = (E.rb.sp - 224#64) + 40#64 →
    r.x2 = BitVec.ofNat 64 nextBs.length →
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x07c#64)
      (IdkpLoopState E r st' s nextBs) E.post

/-! ## 2. Post-Merge Continuation (`+0x06c`) & Field-Merge Arms (`+0x05c`, `+0x108`, `+0x11c`) -/

private theorem idkp_cont_pool_at_6c {r : MachineRegs}
    (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx)
    (st' : IdentityKeyPairStructure) (s : Deser2State) (nextBs : List (BitVec 8)) (curLen : Nat)
    (hlt : nextBs.length < curLen) (hnext_le : nextBs.length ≤ E.bs.length)
    (hd_next : nextBs = E.bs.drop (E.bs.length - nextBs.length))
    (hinv : IdentityKeyPairStructure.decode E.bs =
      decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st' nextBs)
    (hs_inv : s.Inv nextBs.length) (hs : IdkpSavedRegsLoop E.rb r)
    (hih : IdkpDeserLoopIH E curLen) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x06c#64)
      (IdkpLoopState E r st' s nextBs) E.post := by
  have hcode := E.hcode; have hsp224_bd := E.hsp224_bd
  dsimp only [IdkpLoopState, IdkpSavedArea]
  conv => arg 3; arg 2; arg 1; rw [idkp_regs_loop hs]
  sym_open_inv [ProstBufCursorOwn] as ⟨hc168, hc32, hcData⟩
  rw [show (E.rb.sp - 224#64 + 32#64) + 8#64 = E.rb.sp - 224#64 + 40#64 by bv_omega]
  dsimp only [ptsToU64]; sym_steps; sym_branch hzero
  · have hnil : nextBs = [] := List.eq_nil_of_length_eq_zero
      ((ofNat64_eq_zero_iff (by have := E.hbs_cap; unfold FILE_CAP at this; omega)).mp hzero)
    subst hnil
    have hdec_bs : IdentityKeyPairStructure.decode E.bs = some st' := by rw [hinv]; delta decodeFieldsLoop; rfl
    have hexit := s.exit_heap E.γ pl (E.physMin + 4081344) (E.slotsMin + 300)
    have hf := idkpFieldsCap_to_own E.γ (E.rb.sp - 224#64) s st'
    refine idkp_forget_cur3 (E.rb.sp - 224#64) _ _ hsp224_bd (by sep_frame; exact Entails.rfl) ?_
    apply reaches_perm_from_2nd
    · exact idkp_loop_exit_at_2b8 E.m E.slicePtr E.dqSlice E.bs E.physMin E.slotsMin E.stackCap E.rb
        st' (E.physMin + 4081344 + s.remMp + s.remSlack) (E.slotsMin + 300 + 2 * s.remMc)
        E.hsp E.hsp_cap E.hstack_sub E.hsret_bd hdec_bs (by omega) (by omega)
        E.hpl E.hcore E.hrt E.hm E.hlog E.hlog_align E.hlog_bnd (idkpSavedRegsX24_step hs.2)
    · dsimp only [IdkpSavedArea]; rw [E.m_block, E.m_heap]; sep_rw [hf]; sep_rw [hexit]; sep_frame
  · have hpos : 1 ≤ nextBs.length := by
      by_contra hc; have h0 : nextBs.length = 0 := by omega
      simp [h0] at hzero
    have hcp := idkp_cur_pack (E.rb.sp - 224#64)
      (E.slicePtr + BitVec.ofNat 64 (E.bs.length - nextBs.length)) nextBs hc168 hc32 hcData
    apply reaches_perm_from_2nd
    · exact hih nextBs _ st' s hlt hpos hnext_le hd_next hinv hs_inv
        (idkpSavedRegsLoop_step hs) rfl (by bv_omega) rfl
    · dsimp only [IdkpLoopState, IdkpSavedArea]; sep_rw [hcp]; sep_frame

private theorem IdkpPoolEnv.drop_bd (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx)
    {xs : List (BitVec 8)} (hle : xs.length ≤ E.bs.length) :
    (E.slicePtr + BitVec.ofNat 64 (E.bs.length - xs.length)).toNat + xs.length ≤ 2 ^ 64 := by
  have h := cursor_advance_bound E.hs_bd (by omega : E.bs.length - xs.length ≤ E.bs.length)
  rwa [show E.bs.length - (E.bs.length - xs.length) = xs.length by omega] at h

private theorem IdkpPoolEnv.guard_heap (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx) (s : Deser2State) :
    s.Heap E.γ pl (E.physMin + 4081344) (E.slotsMin + 300) =
      s.GuardHeap E.γ pl (E.physMin + 4081344) (E.slotsMin + 300) (mallocPhysCost 72) 64 := by
  dsimp only [Deser2State.Heap, Deser2State.GuardHeap]; rw [deserGuardHeap_ok]

private theorem IdkpPoolEnv.err_25c (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx)
    {r : MachineRegs} (errPtr : BitVec 64) (st : IdentityKeyPairStructure) (pa sa : Nat)
    (hpa : E.physMin ≤ pa) (hsa : E.slotsMin ≤ sa) (hs : IdkpSavedRegsX24 E.rb r) (hx20 : r.x20 = errPtr) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x25c#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea E.rb (E.stackCap - 224) ∗
        ptsToUninit (E.rb.sp - 224#64) 48 ∗ IdkpFieldsStackOwn E.m.Block (E.rb.sp - 224#64) st ∗
        ptsToUninit (E.rb.sp - 224#64 + 96#64) 48 ∗ ptsToUninit (E.rb.sp - 224#64 + 168#64) 8 ∗
        ptsToUninit E.rb.x8 72 ∗ ProstDecodeErrorBoxOwn E.m.Block 4 errPtr ∗
        ptsTo E.slicePtr E.dqSlice E.bs ∗ E.m.Heap pa sa)
      (IdkpPost E.m E.rb.x8 E.slicePtr E.dqSlice E.bs (.error .invalidProtobufEncoding)
        E.physMin E.slotsMin E.stackCap E.rb) :=
  idkp_err_at_25c E.m E.slicePtr E.dqSlice E.bs E.physMin E.slotsMin E.stackCap E.rb
    errPtr st pa sa E.hsp E.hsp_cap E.hstack_sub E.hsret_bd hpa hsa E.hpl E.halloc E.hcore E.hrt E.hm hs hx20

private theorem idkp_bm_ok_at_6c {r : MachineRegs}
    (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx)
    (st' : IdentityKeyPairStructure) (s' : Deser2State)
    (wt : WireType) (rest valBs nextBs : List (BitVec 8)) (curLen : Nat)
    (hrest_lt : rest.length + 1 ≤ curLen) (hrest_le : rest.length ≤ E.bs.length)
    (hd_rest : rest = E.bs.drop (E.bs.length - rest.length))
    (hm_eq : mergeBytes wt rest = some (valBs, nextBs))
    (hinv' : IdentityKeyPairStructure.decode E.bs =
      decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st' nextBs)
    (hs'_inv : s'.Inv nextBs.length) (hs : IdkpSavedRegsLoop E.rb r)
    (hih : IdkpDeserLoopIH E curLen) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x06c#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea E.rb (E.stackCap - 224) ∗
        ptsToUninit (E.rb.sp - 224#64) 32 ∗
        ProstBufCursorOwn (E.rb.sp - 224#64 + 168#64) (E.rb.sp - 224#64 + 32#64)
          ((E.slicePtr + BitVec.ofNat 64 (E.bs.length - rest.length)) +
            BitVec.ofNat 64 (rest.length - nextBs.length)) nextBs ∗
        IdkpFieldsCapOwn E.γ (E.rb.sp - 224#64) s' st' ∗
        ptsToUninit (E.rb.sp - 224#64 + 96#64) 48 ∗ ptsToUninit E.rb.x8 72 ∗
        ptsTo E.slicePtr E.dqSlice (E.bs.take (E.bs.length - rest.length)) ∗
        ptsTo (E.slicePtr + BitVec.ofNat 64 (E.bs.length - rest.length)) E.dqSlice rest ∗
        s'.Heap E.γ pl (E.physMin + 4081344) (E.slotsMin + 300))
      E.post := by
  obtain ⟨_, hnext_lt_rest, hd_next_rest⟩ := mergeBytes_some_suffix hm_eq
  obtain ⟨hnext_le, hd_next⟩ := drop_chain hrest_le hd_rest (by omega) hd_next_rest
  have hptr_eq := cursor_chain_ptr E.slicePtr (nextLen := nextBs.length)
    (by have := E.hbs_cap; unfold FILE_CAP at this; omega) hrest_le (by omega)
  have hsplit := ptsTo_split_at_drop (dq := E.dqSlice) E.hs_bd hrest_le hd_rest
  apply reaches_perm_from_2nd
  · exact idkp_cont_pool_at_6c E st' s' nextBs curLen (by omega) hnext_le hd_next hinv' hs'_inv hs hih
  · rw [hptr_eq, hsplit]; sep_frame

private theorem idkp_tag2_pool_at_5c {r : MachineRegs}
    (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx)
    (st : IdentityKeyPairStructure) (s : Deser2State) (wt : WireType)
    (rest : List (BitVec 8)) (curLen : Nat)
    (hrest_lt : rest.length + 1 ≤ curLen) (hrest_le : rest.length ≤ E.bs.length)
    (hd_rest : rest = E.bs.drop (E.bs.length - rest.length))
    (hinv_step : IdentityKeyPairStructure.decode E.bs =
      match IdentityKeyPairStructure.mergeField st 2 wt rest with
      | none => none
      | some (st', nextBs) => decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st' nextBs)
    (hs_inv : s.Inv curLen) (hs : IdkpSavedRegsLoop E.rb r)
    (hx0 : r.x0 = BitVec.ofNat 64 wt.toNat) (hih : IdkpDeserLoopIH E curLen) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x05c#64)
      (IdkpLoopState E r st s rest) E.post := by
  have hcode := E.hcode; have hv64 := E.hpl.no_veneers identityKeyPairTryFromAtom.id 0x064
  have hsp224_al := E.hsp224_al; have hsp224_bd := E.hsp224_bd; have hbm_st := E.hbm_st
  rcases idkp_off_eq (E.rb.sp - 224#64) with ⟨_, _, _, hoff168, h48_24, _, _, _, _, _⟩
  have hsplit := ptsTo_split_at_drop (dq := E.dqSlice) E.hs_bd hrest_le hd_rest
  let restPtr := E.slicePtr + BitVec.ofNat 64 (E.bs.length - rest.length)
  have hs_rest := s.inv_shrink hs_inv (by omega : rest.length ≤ curLen)
  dsimp only [IdkpLoopState, IdkpSavedArea, IdkpFieldsCapOwn, Deser2State.Heap]
  conv => arg 3; arg 2; arg 1; rw [idkp_regs_loop_x0 hs hx0]
  rw [hsplit]; sym_steps
  have hp1 := wt_ofNat64_trunc8 wt; have hp2 := h48_24; have hp3 := hoff168
  have hp4 : rest.length ≤ 2097152 := by have := E.hbs_cap; unfold FILE_CAP at this; omega
  have hp5 : 1085440 ≤ E.physMin + 4081344 := by omega
  have hp6 : 64 ≤ E.slotsMin + 300 := by omega
  have hp7 : ∀ valBs bs', mergeBytes wt rest = some (valBs, bs') →
      BytesMergeDeserBudgetOk s.c2 valBs.length (E.physMin + 4081344) (E.slotsMin + 300)
        s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc :=
    fun _ _ hm_ok => (s.step2_ok hs_rest (mergeBytes_some_len_add hm_ok) hp5 hp6).1
  sym_call (E.bm_ok wt (E.rb.sp - 224#64 + 72#64) restPtr st.privateKey rest s.c2 s)
  have hcs_c : CalleeSavedPreserved _ _ := ‹_›; have hs_c := idkpSavedRegsLoop_after_call hs hcs_c
  cases hm_eq : mergeBytes wt rest with
  | some p =>
    obtain ⟨valBs, nextBs⟩ := p; dsimp only; sym_open_inv as ⟨hx0_0⟩; rw [hx0_0]; sym_steps
    apply reaches_perm_from_2nd
    · exact idkp_bm_ok_at_6c E { st with privateKey := valBs } (s.step2 valBs.length) wt rest valBs nextBs curLen
        hrest_lt hrest_le hd_rest hm_eq
        (by rw [hinv_step]; dsimp only [IdentityKeyPairStructure.mergeField]; rw [hm_eq]; rfl)
        (s.step2_ok hs_rest (mergeBytes_some_len_add hm_eq) hp5 hp6).2 (idkpSavedRegsLoop_step hs_c) hih
    · dsimp only [IdkpSavedArea, IdkpFieldsCapOwn, Deser2State.Heap, Deser2State.step2, restPtr]; sep_frame
  | none =>
    dsimp only; sym_open_inv as ⟨pa, sa, hpa_le, hsa_le⟩
    have hm72 := m72_phys_eq
    have hf1 : RustVecU8CapOwn (MallocngBlock E.γ) (E.rb.sp - 224#64 + 48#64) .full s.c1 st.publicKey ⊢
        RustVecU8Own (MallocngBlock E.γ) (E.rb.sp - 224#64 + 48#64) .full st.publicKey := rustVecU8CapOwn_to_own
    refine Reaches.mono_pre
      (by sep_rw [prostDecodeErr0Own_peek_nz (MallocngBlock E.γ) (callRetRegs hcs_c).x0]; exact Entails.rfl) ?_
    sym_open_inv as ⟨herr_nz⟩; sym_branch hcbnz
    · rw [E.post_err (by rw [hinv_step]; dsimp only [IdentityKeyPairStructure.mergeField]; rw [hm_eq]; rfl)]
      dsimp only [ptsToU64]
      refine idkp_reaches_forget (E.rb.sp - 224#64 + 168#64) (leBytes64 (E.rb.sp - 224#64 + 32#64)) 8 rfl
        (by sep_frame; exact Entails.rfl) ?_
      apply reaches_perm_from_2nd
      · exact idkp_push_tag2_at_368 E.m E.slicePtr E.dqSlice E.bs E.physMin E.slotsMin E.stackCap E.rb
          _ st pa sa E.hsp E.hsp_cap E.hstack_sub E.hsret_bd (by omega) (by omega) (by omega) (by omega)
          E.hpl E.halloc E.hcore E.hrt E.hm E.hwire (idkpSavedRegsX24_step hs_c.2) rfl
      · dsimp only [IdkpSavedArea, IdkpFieldsStackOwn]
        rw [ptsToUninit_add (addr := E.rb.sp - 224#64) (m := 32) (n := 16) (by decide), hsplit, E.m_block, E.m_heap]
        sep_rw [hf1]; sep_frame
    · exfalso; simp only [bne_eq_false_iff_eq] at hcbnz; exact herr_nz hcbnz

private theorem idkp_tag1_pool_at_108 {r : MachineRegs}
    (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx)
    (st : IdentityKeyPairStructure) (s : Deser2State) (wt : WireType)
    (rest : List (BitVec 8)) (curLen : Nat)
    (hrest_lt : rest.length + 1 ≤ curLen) (hrest_le : rest.length ≤ E.bs.length)
    (hd_rest : rest = E.bs.drop (E.bs.length - rest.length))
    (hinv_step : IdentityKeyPairStructure.decode E.bs =
      match IdentityKeyPairStructure.mergeField st 1 wt rest with
      | none => none
      | some (st', nextBs) => decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st' nextBs)
    (hs_inv : s.Inv curLen) (hs : IdkpSavedRegsLoop E.rb r)
    (hx0 : r.x0 = BitVec.ofNat 64 wt.toNat) (hih : IdkpDeserLoopIH E curLen) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x108#64)
      (IdkpLoopState E r st s rest) E.post := by
  have hcode := E.hcode; have hv110 := E.hpl.no_veneers identityKeyPairTryFromAtom.id 0x110
  have hsp224_al := E.hsp224_al; have hsp224_bd := E.hsp224_bd; have hbm_st := E.hbm_st
  have hoff168 := (idkp_off_eq (E.rb.sp - 224#64)).2.2.2.1
  have hsplit := ptsTo_split_at_drop (dq := E.dqSlice) E.hs_bd hrest_le hd_rest
  let restPtr := E.slicePtr + BitVec.ofNat 64 (E.bs.length - rest.length)
  have hs_rest := s.inv_shrink hs_inv (by omega : rest.length ≤ curLen)
  dsimp only [IdkpLoopState, IdkpSavedArea, IdkpFieldsCapOwn, Deser2State.Heap]
  conv => arg 3; arg 2; arg 1; rw [idkp_regs_loop_x0 hs hx0]
  rw [hsplit]; sym_steps
  have hp1 := wt_ofNat64_trunc8 wt; have hp3 := hoff168
  have hp4 : rest.length ≤ 2097152 := by have := E.hbs_cap; unfold FILE_CAP at this; omega
  have hp5 : 1085440 ≤ E.physMin + 4081344 := by omega
  have hp6 : 64 ≤ E.slotsMin + 300 := by omega
  have hp7 : ∀ valBs bs', mergeBytes wt rest = some (valBs, bs') →
      BytesMergeDeserBudgetOk s.c1 valBs.length (E.physMin + 4081344) (E.slotsMin + 300)
        s.remW s.remCnt s.remSlack s.liveMp s.remMp s.liveMc s.remMc :=
    fun _ _ hm_ok => (s.step1_ok hs_rest (mergeBytes_some_len_add hm_ok) hp5 hp6).1
  sym_call (E.bm_ok wt (E.rb.sp - 224#64 + 48#64) restPtr st.publicKey rest s.c1 s)
  have hcs_c : CalleeSavedPreserved _ _ := ‹_›; have hs_c := idkpSavedRegsLoop_after_call hs hcs_c
  cases hm_eq : mergeBytes wt rest with
  | some p =>
    obtain ⟨valBs, nextBs⟩ := p; dsimp only; sym_open_inv as ⟨hx0_0⟩; rw [hx0_0]; sym_steps
    apply reaches_perm_from_2nd
    · exact idkp_bm_ok_at_6c E { st with publicKey := valBs } (s.step1 valBs.length) wt rest valBs nextBs curLen
        hrest_lt hrest_le hd_rest hm_eq
        (by rw [hinv_step]; dsimp only [IdentityKeyPairStructure.mergeField]; rw [hm_eq]; rfl)
        (s.step1_ok hs_rest (mergeBytes_some_len_add hm_eq) hp5 hp6).2 (idkpSavedRegsLoop_step hs_c) hih
    · dsimp only [IdkpSavedArea, IdkpFieldsCapOwn, Deser2State.Heap, Deser2State.step1, restPtr]; sep_frame
  | none =>
    dsimp only; sym_open_inv as ⟨pa, sa, hpa_le, hsa_le⟩
    have hm72 := m72_phys_eq
    have hf2 : RustVecU8CapOwn (MallocngBlock E.γ) (E.rb.sp - 224#64 + 72#64) .full s.c2 st.privateKey ⊢
        RustVecU8Own (MallocngBlock E.γ) (E.rb.sp - 224#64 + 72#64) .full st.privateKey := rustVecU8CapOwn_to_own
    refine Reaches.mono_pre
      (by sep_rw [prostDecodeErr0Own_peek_nz (MallocngBlock E.γ) (callRetRegs hcs_c).x0]; exact Entails.rfl) ?_
    sym_open_inv as ⟨herr_nz⟩; sym_branch hcbz
    · exfalso; simp only [beq_iff_eq] at hcbz; exact herr_nz hcbz
    · sym_step
      rw [E.post_err (by rw [hinv_step]; dsimp only [IdentityKeyPairStructure.mergeField]; rw [hm_eq]; rfl)]
      dsimp only [ptsToU64]
      refine idkp_reaches_forget (E.rb.sp - 224#64 + 168#64) (leBytes64 (E.rb.sp - 224#64 + 32#64)) 8 rfl
        (by sep_frame; exact Entails.rfl) ?_
      apply reaches_perm_from_2nd
      · exact idkp_push_tag1_at_344 E.m E.slicePtr E.dqSlice E.bs E.physMin E.slotsMin E.stackCap E.rb
          _ st pa sa E.hsp E.hsp_cap E.hstack_sub E.hsret_bd (by omega) (by omega) (by omega) (by omega)
          E.hpl E.halloc E.hcore E.hrt E.hm E.hwire (idkpSavedRegsX24_step hs_c.2) rfl
      · dsimp only [IdkpSavedArea, IdkpFieldsStackOwn]
        rw [ptsToUninit_add (addr := E.rb.sp - 224#64) (m := 32) (n := 16) (by decide), hsplit, E.m_block, E.m_heap]
        sep_rw [hf2]; sep_frame

private theorem idkp_skip_pool_at_11c {r : MachineRegs}
    (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx)
    (st : IdentityKeyPairStructure) (s : Deser2State) (wt : WireType) (tag32 : BitVec 32)
    (rest : List (BitVec 8)) (curLen : Nat)
    (hrest_lt : rest.length + 1 ≤ curLen) (hrest_le : rest.length ≤ E.bs.length)
    (hd_rest : rest = E.bs.drop (E.bs.length - rest.length))
    (hinv_step : IdentityKeyPairStructure.decode E.bs =
      match skipUnknown st tag32.toNat wt rest with
      | none => none
      | some (st', nextBs) => decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st' nextBs)
    (hs_inv : s.Inv curLen) (hs : IdkpSavedRegsLoop E.rb r)
    (hx0 : r.x0 = BitVec.ofNat 64 wt.toNat) (hx1 : r.x1 = BitVec.zeroExtend 64 tag32)
    (hih : IdkpDeserLoopIH E curLen) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x11c#64)
      (IdkpLoopState E r st s rest) E.post := by
  have hcode := E.hcode; have hv124 := E.hpl.no_veneers identityKeyPairTryFromAtom.id 0x124
  have hsp224_al := E.hsp224_al; have hsp224_bd := E.hsp224_bd; have hsk_st := E.hsub_st.2.1
  have hoff168 := (idkp_off_eq (E.rb.sp - 224#64)).2.2.2.1
  have hms72 : mallocSlotsCost 72 ≤ 64 := by have := mallocSlotsCost_le_32 72; omega
  have hsplit := ptsTo_split_at_drop (dq := E.dqSlice) E.hs_bd hrest_le hd_rest
  let restPtr := E.slicePtr + BitVec.ofNat 64 (E.bs.length - rest.length)
  dsimp only [IdkpLoopState, IdkpSavedArea]
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x0 := BitVec.ofNat 64 wt.toNat, x1 := BitVec.zeroExtend 64 tag32, x19 := E.rb.x8,
      x21 := (E.rb.sp - 224#64) + 48#64, x24 := speTagBaseWord + 9#64,
      x29 := (E.rb.sp - 224#64) + 144#64, sp := E.rb.sp - 224#64 } by
    rcases hs with ⟨h21, h24, hsp, h29, h19, _⟩; cases r; dsimp at *; subst hx0 hx1 h21 h24 hsp h29 h19; rfl]
  rw [hsplit, E.guard_heap s]; dsimp only [Deser2State.GuardHeap]; sym_steps
  have hp1 := wt_ofNat64_trunc8 wt; have hp2 := tag_ze64_trunc32 tag32; have hp3 := hoff168
  have hp4 : (BitVec.zeroExtend 64 (BitVec.truncate 32 100#64)).truncate 32 = BitVec.ofNat 32 100 := rfl
  have hp5 : 100 < 2 ^ 32 := by decide
  have hp6 : rest.length < 2 ^ 64 := by have := E.hbs_cap; unfold FILE_CAP at this; omega
  have hp7 : mallocPhysCost 72 ≤ mallocPhysCost 72 := Nat.le_refl _
  sym_call (E.skip_ok wt tag32 restPtr rest s)
  have hcs_c : CalleeSavedPreserved _ _ := ‹_›; have hs_c := idkpSavedRegsLoop_after_call hs hcs_c
  cases hm_eq : skipField (2 * rest.length + 2) 100 tag32.toNat wt rest with
  | some nextBs =>
    dsimp only; rw [deserGuardHeap_ok]; sym_open_inv as ⟨hx0_0⟩
    obtain ⟨hnext_le_rest, hd_next_rest⟩ :=
      skipField_some_suffix (2 * rest.length + 2) 100 tag32.toNat wt rest nextBs hm_eq
    obtain ⟨hnext_le, hd_next⟩ := drop_chain hrest_le hd_rest hnext_le_rest hd_next_rest
    have hptr_eq := cursor_chain_ptr E.slicePtr (nextLen := nextBs.length)
      (by have := E.hbs_cap; unfold FILE_CAP at this; omega) hrest_le hnext_le_rest
    dsimp only [restPtr]; rw [hx0_0, hptr_eq]; sym_steps
    have hrl100 : recursionLimit = 100 := rfl
    have hinv' : IdentityKeyPairStructure.decode E.bs =
        decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st nextBs := by
      rw [hinv_step]; dsimp only [skipUnknown]; rw [hrl100, hm_eq]; rfl
    apply reaches_perm_from_2nd
    · exact idkp_cont_pool_at_6c E st s nextBs curLen (by omega) hnext_le hd_next hinv'
        (s.inv_shrink hs_inv (by omega)) (idkpSavedRegsLoop_step hs_c) hih
    · dsimp only [IdkpLoopState, IdkpSavedArea, Deser2State.Heap]; rw [hsplit]; sep_frame
  | none =>
    dsimp only; rw [deserGuardHeap_err]; sym_open_inv as ⟨pa, sa, hpa_le, hsa_le⟩
    have hm72 := m72_phys_eq; have hf := idkpFieldsCap_to_own E.γ (E.rb.sp - 224#64) s st
    refine Reaches.mono_pre
      (by sep_rw [prostDecodeErr0Own_peek_nz (MallocngBlock E.γ) (callRetRegs hcs_c).x0]; exact Entails.rfl) ?_
    sym_open_inv as ⟨herr_nz⟩
    refine Reaches.mono_pre
      (by sep_rw [prostDecodeErr0Own_to_box4 (MallocngBlock E.γ) (callRetRegs hcs_c).x0]; exact Entails.rfl) ?_
    sym_branch hcbz
    · exfalso; simp only [beq_iff_eq] at hcbz; exact herr_nz hcbz
    · sym_steps to 0x25c
      have hrl100 : recursionLimit = 100 := rfl
      have hnone : IdentityKeyPairStructure.decode E.bs = none := by
        rw [hinv_step]; dsimp only [skipUnknown]; rw [hrl100, hm_eq]; rfl
      rw [E.post_err hnone]; dsimp only [ptsToU64]
      refine idkp_reaches_forget (E.rb.sp - 224#64 + 168#64) (leBytes64 (E.rb.sp - 224#64 + 32#64)) 8 rfl
        (by sep_frame; exact Entails.rfl) ?_
      have hm48 := ptsToUninit_add (addr := E.rb.sp - 224#64) (m := 32) (n := 16) (by decide)
      apply reaches_perm_from_2nd
      · exact E.err_25c _ st pa sa (by omega) (by omega) (idkpSavedRegsX24_step hs_c.2) rfl
      · dsimp only [IdkpSavedArea]; rw [hm48, hsplit, E.m_block, E.m_heap]; sep_rw [hf]; sep_frame

/-! ## 3. Key Dispatcher (`+0x0dc`), `decode_varint_slice` (`+0x0a8`), `decode_varint_slow` (`+0x130`) -/

private theorem idkp_forget_cursor_pool_to_err {r : MachineRegs}
    (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx) (pc : BitVec 64)
    (st : IdentityKeyPairStructure) (s : Deser2State) (rest : List (BitVec 8))
    (hk : Reaches onExit pc
      (ctx ∗ regsOwn r ∗ IdkpSavedArea E.rb (E.stackCap - 224) ∗
        ptsToUninit (E.rb.sp - 224#64) 48 ∗ IdkpFieldsStackOwn E.m.Block (E.rb.sp - 224#64) st ∗
        ptsToUninit (E.rb.sp - 224#64 + 96#64) 48 ∗ ptsToUninit (E.rb.sp - 224#64 + 168#64) 8 ∗
        ptsToUninit E.rb.x8 72 ∗ ptsTo E.slicePtr E.dqSlice E.bs ∗
        E.m.Heap (E.physMin + 4081344 + s.remMp + s.remSlack) (E.slotsMin + 300 + 2 * s.remMc))
      (IdkpPost E.m E.rb.x8 E.slicePtr E.dqSlice E.bs (.error .invalidProtobufEncoding)
        E.physMin E.slotsMin E.stackCap E.rb)) :
    Reaches onExit pc (IdkpLoopState E r st s rest)
      (IdkpPost E.m E.rb.x8 E.slicePtr E.dqSlice E.bs (.error .invalidProtobufEncoding)
        E.physMin E.slotsMin E.stackCap E.rb) := by
  dsimp only [IdkpLoopState]
  sym_open_inv [ProstBufCursorOwn] as ⟨_, _, _⟩
  rw [show (E.rb.sp - 224#64 + 32#64) + 8#64 = E.rb.sp - 224#64 + 40#64 by bv_omega]; dsimp only [ptsToU64]
  have hexit := s.exit_heap E.γ pl (E.physMin + 4081344) (E.slotsMin + 300)
  have hf := idkpFieldsCap_to_own E.γ (E.rb.sp - 224#64) s st
  refine idkp_forget_cur3 (E.rb.sp - 224#64) _ _ E.hsp224_bd (by sep_frame; exact Entails.rfl) ?_
  apply reaches_perm_from_2nd hk; rw [E.m_block, E.m_heap]; sep_rw [hf]; sep_rw [hexit]; sep_frame

private theorem idkp_dispatch_pool_at_dc {r : MachineRegs}
    (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx)
    (key : BitVec 64) (st : IdentityKeyPairStructure) (s : Deser2State)
    (curBs rest : List (BitVec 8))
    (hcur_pos : 1 ≤ curBs.length) (hcur_le : curBs.length ≤ E.bs.length)
    (hd_cur : curBs = E.bs.drop (E.bs.length - curBs.length))
    (hdec : decodeVarint curBs = some (key, rest))
    (hinv : IdentityKeyPairStructure.decode E.bs =
      decodeFieldsLoop IdentityKeyPairStructure.mergeField curBs.length st curBs)
    (hs_inv : s.Inv curBs.length) (hs : IdkpSavedRegsLoop E.rb r) (hx20 : r.x20 = key)
    (hih : IdkpDeserLoopIH E curBs.length) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x0dc#64)
      (IdkpLoopState E r st s rest) E.post := by
  have hcode := E.hcode
  have hne : curBs ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨k, hk1, hkle, hdrop_k⟩ := decodeVarintAux_suffix curBs 0 0 key rest hdec
  have hrest_lt : rest.length + 1 ≤ curBs.length := by rw [hdrop_k, List.length_drop]; omega
  obtain ⟨hrest_le, hd_rest⟩ := drop_chain hcur_le hd_cur (by omega) (suffix_of_drop_k hkle hdrop_k).2
  dsimp only [IdkpLoopState]
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := E.rb.x8, x20 := key, x21 := (E.rb.sp - 224#64) + 48#64,
      x24 := speTagBaseWord + 9#64, x29 := (E.rb.sp - 224#64) + 144#64, sp := E.rb.sp - 224#64 } by
    rcases hs with ⟨h21, h24, hsp, h29, h19, _⟩; cases r; dsimp at *; subst hx20 h21 h24 hsp h29 h19; rfl]
  sym_steps; sym_branch hhi32
  · rw [ubfm64_lsr32_eq] at hhi32
    rw [E.post_err (hinv.trans (decodeLoop_step_key_none _ hne (decodeKey_of_ge32 hdec (lsr32_bne_zero_iff.mp hhi32))))]
    exact idkp_forget_cursor_pool_to_err E _ st s rest
      (idkp_from_at_230 E.m E.slicePtr E.dqSlice E.bs E.physMin E.slotsMin E.stackCap E.rb st _ _
        E.hsp E.hsp_cap E.hstack_sub E.hsret_bd (by omega) (by omega) (by omega) (by omega)
        E.hpl E.halloc E.hcore E.hrt E.hm E.hwire (idkpSavedRegsX24_step hs.2))
  · rw [ubfm64_lsr32_eq] at hhi32
    have hlt32 : key.toNat < 2 ^ 32 := by
      by_contra hc; exact absurd ((lsr32_bne_zero_iff (key := key)).mpr (by omega)) (by simp [hhi32])
    sym_steps; sym_branch hwt6
    · have hwt_none : WireType.ofNat? (key.toNat % 8) = none := by
        rw [← key_and7_toNat key]; exact wireType_ofNat_of_ge6 (by simpa using hwt6)
      rw [E.post_err (hinv.trans (decodeLoop_step_key_none _ hne (decodeKey_of_wt_none hdec hlt32 hwt_none)))]
      exact idkp_forget_cursor_pool_to_err E _ st s rest
        (idkp_from_at_23c E.m E.slicePtr E.dqSlice E.bs E.physMin E.slotsMin E.stackCap E.rb st _ _
          E.hsp E.hsp_cap E.hstack_sub E.hsret_bd (by omega) (by omega) (by omega) (by omega)
          E.hpl E.halloc E.hcore E.hrt E.hm E.hwire (idkpSavedRegsX24_step hs.2))
    · have hlt6 : (key &&& 0x7#64) < 6#64 := by
        have hnot : ¬ (6#64 ≤ (key &&& 0x7#64)) := by simpa using hwt6
        rw [BitVec.lt_def]; rw [BitVec.le_def] at hnot
        change (key &&& 0x7#64).toNat < 6; change ¬ (6 ≤ (key &&& 0x7#64).toNat) at hnot; omega
      obtain ⟨wt, hwt_some, hwt_bv⟩ := wireType_ofNat_of_lt6 hlt6
      rw [key_and7_toNat] at hwt_some
      let tag32 : BitVec 32 := (key.truncate 32) >>> 3
      have htag_nat : tag32.toNat = key.toNat / 8 := lsr_w_3_toNat hlt32
      sym_step; rw [ubfm32_lsr3_eq key]; sym_branch htag0
      · have ht0 : tag32.toNat = 0 := (bv32_eq_ofNat_iff tag32 0 (by decide)).mp (by simpa [trunc32_ze64] using htag0)
        rw [E.post_err (hinv.trans (decodeLoop_step_key_none _ hne (decodeKey_of_tag0 hdec hlt32 hwt_some (by omega))))]
        exact idkp_forget_cursor_pool_to_err E _ st s rest
          (idkp_from_at_248 E.m E.slicePtr E.dqSlice E.bs E.physMin E.slotsMin E.stackCap E.rb st _ _
            E.hsp E.hsp_cap E.hstack_sub E.hsret_bd (by omega) (by omega) (by omega) (by omega)
            E.hpl E.halloc E.hcore E.hrt E.hm E.hwire (idkpSavedRegsX24_step hs.2))
      · have ht_ne0 : tag32.toNat ≠ 0 := fun h0 =>
          (by simpa [trunc32_ze64] using htag0 : tag32 ≠ 0#32) ((bv32_eq_ofNat_iff tag32 0 (by decide)).mpr h0)
        have hdk := decodeKey_of_valid hdec hlt32 hwt_some (by omega) htag_nat
        have hloop_step := hinv.trans (decodeLoop_step_key_some IdentityKeyPairStructure.mergeField
          (st := st) (fun _ _ _ _ _ _ h => (ikp_mergeField_some_suffix h).1) hdk)
        sym_steps; sym_branch htag2
        · have ht2 : tag32.toNat = 2 := (bv32_eq_ofNat_iff tag32 2 (by decide)).mp (by simpa [trunc32_ze64] using htag2)
          refine idkp_tag2_pool_at_5c E st s wt rest curBs.length hrest_lt hrest_le hd_rest ?_
            hs_inv (idkpSavedRegsLoop_step hs) hwt_bv hih
          rw [hloop_step, ht2]; cases IdentityKeyPairStructure.mergeField st 2 wt rest <;> rfl
        · have ht_ne2 : tag32.toNat ≠ 2 := fun h2 =>
            (by simpa [trunc32_ze64] using htag2 : tag32 ≠ 2#32) ((bv32_eq_ofNat_iff tag32 2 (by decide)).mpr h2)
          sym_steps; sym_branch htag_ne1
          · have ht_ne1 : tag32.toNat ≠ 1 := fun h1 =>
              (by simpa [trunc32_ze64] using htag_ne1 : tag32 ≠ 1#32) ((bv32_eq_ofNat_iff tag32 1 (by decide)).mpr h1)
            have hmf_skip : IdentityKeyPairStructure.mergeField st tag32.toNat wt rest =
                skipUnknown st tag32.toNat wt rest := by
              unfold IdentityKeyPairStructure.mergeField
              match hm : tag32.toNat with
              | 0 => exact absurd hm ht_ne0 | 1 => exact absurd hm ht_ne1
              | 2 => exact absurd hm ht_ne2 | _ + 3 => rfl
            refine idkp_skip_pool_at_11c E st s wt tag32 rest curBs.length hrest_lt hrest_le hd_rest ?_
              hs_inv (idkpSavedRegsLoop_step hs) hwt_bv rfl hih
            rw [hloop_step, hmf_skip]; cases skipUnknown st tag32.toNat wt rest <;> rfl
          · have ht1 : tag32.toNat = 1 := (bv32_eq_ofNat_iff tag32 1 (by decide)).mp (by simpa [trunc32_ze64] using htag_ne1)
            refine idkp_tag1_pool_at_108 E st s wt rest curBs.length hrest_lt hrest_le hd_rest ?_
              hs_inv (idkpSavedRegsLoop_step hs) hwt_bv hih
            rw [hloop_step, ht1]; cases IdentityKeyPairStructure.mergeField st 1 wt rest <;> rfl

private theorem idkp_key_slice_pool_at_a8 {r : MachineRegs}
    (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx)
    (st : IdentityKeyPairStructure) (s : Deser2State) (curBs : List (BitVec 8))
    (hcur_pos : 1 ≤ curBs.length) (hcur_le : curBs.length ≤ E.bs.length)
    (hd_cur : curBs = E.bs.drop (E.bs.length - curBs.length))
    (hcond : ∃ hne : curBs ≠ [], 11 ≤ curBs.length ∨ (curBs.getLast hne).getLsbD 7 = false)
    (hinv : IdentityKeyPairStructure.decode E.bs =
      decodeFieldsLoop IdentityKeyPairStructure.mergeField curBs.length st curBs)
    (hs_inv : s.Inv curBs.length) (hs : IdkpSavedRegsLoop E.rb r)
    (hx1 : r.x1 = E.slicePtr + BitVec.ofNat 64 (E.bs.length - curBs.length))
    (hx2 : r.x2 = BitVec.ofNat 64 curBs.length)
    (hx23 : r.x23 = (E.rb.sp - 224#64) + 32#64) (hx22 : r.x22 = (E.rb.sp - 224#64) + 40#64)
    (hih : IdkpDeserLoopIH E curBs.length) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x0a8#64)
      (IdkpLoopState E r st s curBs) E.post := by
  have hcode := E.hcode; have hvac := E.hpl.no_veneers identityKeyPairTryFromAtom.id 0x0ac
  have hsp224_al := E.hsp224_al; have hsp224_bd := E.hsp224_bd; have hdvs_st := E.hsub_st.1
  have hoff96 := (idkp_off_eq (E.rb.sp - 224#64)).1
  have hms72 : mallocSlotsCost 72 ≤ 64 := by have := mallocSlotsCost_le_32 72; omega
  have hsret24_bd : (E.rb.sp - 224#64 + 96#64).toNat + 24 ≤ 2 ^ 64 := sp0_off_bd hsp224_bd (by decide)
  have hcur_bd := E.drop_bd hcur_le
  have hsplit := ptsTo_split_at_drop (dq := E.dqSlice) E.hs_bd hcur_le hd_cur
  have hu48_split := idkp_uninit_split (E.rb.sp - 224#64) 96 24 144 (by omega) (by omega)
  let curPtr := E.slicePtr + BitVec.ofNat 64 (E.bs.length - curBs.length)
  dsimp only [IdkpLoopState, IdkpSavedArea]
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x1 := curPtr, x2 := BitVec.ofNat 64 curBs.length, x19 := E.rb.x8,
      x21 := (E.rb.sp - 224#64) + 48#64, x22 := (E.rb.sp - 224#64) + 40#64,
      x23 := (E.rb.sp - 224#64) + 32#64, x24 := speTagBaseWord + 9#64,
      x29 := (E.rb.sp - 224#64) + 144#64, sp := E.rb.sp - 224#64 } by
    rcases hs with ⟨h21, h24, hsp, h29, h19, _⟩; cases r; dsimp at *
    subst hx1 hx2 hx22 hx23 h21 h24 hsp h29 h19; rfl]
  rw [hsplit, hu48_split, E.guard_heap s]; dsimp only [Deser2State.GuardHeap]; sym_steps
  have hp1 := hoff96; have hp3 : mallocPhysCost 72 ≤ mallocPhysCost 72 := Nat.le_refl _
  have hp2 : curBs.length < 2 ^ 64 := by have := E.hbs_cap; unfold FILE_CAP at this; omega
  sym_call (E.dvs_ok curPtr curBs s)
  have hcs_c : CalleeSavedPreserved _ _ := ‹_›; have hs_c := idkpSavedRegsLoop_after_call hs hcs_c
  have hm48_sret : ptsToUninit (E.rb.sp - 224#64 + 96#64) 48 =
      (ptsToUninit (E.rb.sp - 224#64 + 96#64) 8 ∗ ptsToUninit (E.rb.sp - 224#64 + 104#64) 8 ∗
       ptsToUninit (E.rb.sp - 224#64 + 112#64) 8 ∗ ptsToUninit (E.rb.sp - 224#64 + 120#64) 24) := by
    rw [idkp_uninit_split (E.rb.sp - 224#64) 96 8 144 (by omega) (by omega),
        idkp_uninit_split (E.rb.sp - 224#64) 104 8 144 (by omega) (by omega),
        idkp_uninit_split (E.rb.sp - 224#64) 112 8 144 (by omega) (by omega)]
  cases hdec : decodeVarint curBs with
  | some p =>
    obtain ⟨key, rest⟩ := p; dsimp only; rw [deserGuardHeap_ok]
    obtain ⟨k, hk1, hkle, hdrop_k⟩ := decodeVarintAux_suffix curBs 0 0 key rest hdec
    have hrest_le_cur : rest.length ≤ curBs.length := by rw [hdrop_k, List.length_drop]; omega
    obtain ⟨hrest_le, hd_rest⟩ := drop_chain hcur_le hd_cur hrest_le_cur (suffix_of_drop_k hkle hdrop_k).2
    sym_open_inv [ProstBufCursorOwn] as ⟨hc168, hc32, _⟩
    rw [show (E.rb.sp - 224#64 + 32#64) + 8#64 = E.rb.sp - 224#64 + 40#64 by bv_omega]
    dsimp only [ptsToU64]; sym_steps; sym_branch hblo
    · exfalso
      have hlt_bv : BitVec.ofNat 64 curBs.length < BitVec.ofNat 64 (curBs.length - rest.length) := by simpa using hblo
      have := E.hbs_cap
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold FILE_CAP at this; omega),
        Nat.mod_eq_of_lt (by unfold FILE_CAP at this; omega)] at hlt_bv; omega
    · sym_step; sym_step; sym_step; sym_step; sym_step
      refine idkp_reaches_forget (E.rb.sp - 224#64 + 96#64) (leBytes64 0#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
      refine idkp_reaches_forget (E.rb.sp - 224#64 + 104#64) (leBytes64 key) 8 rfl (by sep_frame; exact Entails.rfl) ?_
      refine idkp_reaches_forget (E.rb.sp - 224#64 + 112#64)
        (leBytes64 (BitVec.ofNat 64 (curBs.length - rest.length))) 8 rfl (by sep_frame; exact Entails.rfl) ?_
      have hptr_add : E.bs.length - curBs.length + (curBs.length - rest.length) = E.bs.length - rest.length := by omega
      have hlen_sub : BitVec.ofNat 64 curBs.length - BitVec.ofNat 64 (curBs.length - rest.length) =
          BitVec.ofNat 64 rest.length := by
        rw [bv64_ofNat_sub (by omega) (by have := E.hbs_cap; unfold FILE_CAP at this; omega)]; congr 1; omega
      have hcp := idkp_cur_pack (E.rb.sp - 224#64)
        (E.slicePtr + BitVec.ofNat 64 (E.bs.length - rest.length)) rest hc168 hc32 (E.drop_bd hrest_le)
      apply reaches_perm_from_2nd
      · exact idkp_dispatch_pool_at_dc E key st s curBs rest hcur_pos hcur_le hd_cur hdec hinv
          hs_inv (idkpSavedRegsLoop_step hs_c) rfl hih
      · dsimp only [IdkpLoopState, IdkpSavedArea, Deser2State.Heap]
        rw [hm48_sret, hsplit, hptr_add, hlen_sub]; sep_rw [hcp]; sep_frame
  | none =>
    dsimp only; rw [deserGuardHeap_err]
    sym_open_inv as ⟨boxPtr, pad8, pa, sa, hpad8, hpa_le, hsa_le⟩
    sym_open_inv [ProstBufCursorOwn] as ⟨_, _, _⟩
    rw [show (E.rb.sp - 224#64 + 32#64) + 8#64 = E.rb.sp - 224#64 + 40#64 by bv_omega]; dsimp only [ptsToU64]
    refine Reaches.mono_pre
      (by sep_rw [prostDecodeErr0Own_to_box4 (MallocngBlock E.γ) boxPtr]; exact Entails.rfl) ?_
    sym_steps to 0x25c
    have hne : curBs ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [E.post_err (hinv.trans (decodeLoop_step_key_none _ hne (by simp [decodeKey, hdec])))]
    refine idkp_reaches_forget (E.rb.sp - 224#64 + 96#64) (leBytes64 1#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (E.rb.sp - 224#64 + 104#64) (leBytes64 boxPtr) 8 rfl (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (E.rb.sp - 224#64 + 112#64) pad8 8 hpad8 (by sep_frame; exact Entails.rfl) ?_
    have hm72 := m72_phys_eq; have hf := idkpFieldsCap_to_own E.γ (E.rb.sp - 224#64) s st
    refine idkp_forget_cur3 (E.rb.sp - 224#64) _ _ hsp224_bd (by sep_frame; exact Entails.rfl) ?_
    apply reaches_perm_from_2nd
    · exact E.err_25c boxPtr st pa sa (by omega) (by omega) (idkpSavedRegsX24_step hs_c.2) rfl
    · dsimp only [IdkpSavedArea]; rw [hm48_sret, hsplit, E.m_block, E.m_heap]; sep_rw [hf]; sep_frame

private theorem idkp_key_slow_pool_at_130 {r : MachineRegs}
    (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx)
    (st : IdentityKeyPairStructure) (s : Deser2State) (curBs : List (BitVec 8))
    (hcur_pos : 1 ≤ curBs.length) (hcur_le : curBs.length ≤ E.bs.length)
    (hd_cur : curBs = E.bs.drop (E.bs.length - curBs.length))
    (hinv : IdentityKeyPairStructure.decode E.bs =
      decodeFieldsLoop IdentityKeyPairStructure.mergeField curBs.length st curBs)
    (hs_inv : s.Inv curBs.length) (hs : IdkpSavedRegsLoop E.rb r)
    (hih : IdkpDeserLoopIH E curBs.length) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x130#64)
      (IdkpLoopState E r st s curBs) E.post := by
  have hcode := E.hcode; have hv134 := E.hpl.no_veneers identityKeyPairTryFromAtom.id 0x134
  have hsp224_al := E.hsp224_al; have hsp224_bd := E.hsp224_bd; have hsl_st := E.hsub_st.2.2
  have hoff168 := (idkp_off_eq (E.rb.sp - 224#64)).2.2.2.1
  have hsplit := ptsTo_split_at_drop (dq := E.dqSlice) E.hs_bd hcur_le hd_cur
  let curPtr := E.slicePtr + BitVec.ofNat 64 (E.bs.length - curBs.length)
  dsimp only [IdkpLoopState, IdkpSavedArea, Deser2State.Heap]
  conv => arg 3; arg 2; arg 1; rw [idkp_regs_loop hs]
  sym_open_inv [ProstBufCursorOwn] as ⟨hc168, hc32, hcData⟩
  rw [hsplit]; sym_steps
  have hp1 := hoff168
  have hp2 : curBs.length < 2 ^ 64 := by have := E.hbs_cap; unfold FILE_CAP at this; omega
  have hslice_pack : (ptsToU64 (E.rb.sp - 224#64 + 32#64) .full curPtr ∗
       ptsToU64 (E.rb.sp - 224#64 + 32#64 + 8#64) .full (BitVec.ofNat 64 curBs.length)) ⊢
      SliceRefOwn (E.rb.sp - 224#64 + 32#64) curPtr curBs.length := Entails.rfl
  refine Reaches.mono_pre (by sep_rw [hslice_pack]; exact Entails.rfl) ?_
  sym_call (E.slow_ok curPtr curBs s)
  have hcs_c : CalleeSavedPreserved _ _ := ‹_›; have hs_c := idkpSavedRegsLoop_after_call hs hcs_c
  dsimp only [DecodeVarintSlowPost, SliceRefOwn]
  cases hvs : varintSlow curBs with
  | some p =>
    obtain ⟨key, k⟩ := p; dsimp only; sym_open_inv as ⟨hx0_0, hx1_key⟩
    obtain ⟨hk1, hkle, hdec⟩ := (varintSlow_some_iff curBs key k).mp hvs
    let rest := curBs.drop k
    have hrest_len : rest.length = curBs.length - k := List.length_drop
    have hrest_le_cur : rest.length ≤ curBs.length := by rw [hrest_len]; omega
    have hk_eq : k = curBs.length - rest.length := by rw [hrest_len]; omega
    obtain ⟨hrest_le, hd_rest⟩ := drop_chain hcur_le hd_cur hrest_le_cur (suffix_of_drop_k hkle rfl).2
    have hptr_eq : curPtr + BitVec.ofNat 64 k = E.slicePtr + BitVec.ofNat 64 (E.bs.length - rest.length) := by
      dsimp only [curPtr]; rw [hk_eq]
      exact cursor_chain_ptr E.slicePtr (nextLen := rest.length)
        (by have := E.hbs_cap; unfold FILE_CAP at this; omega) hcur_le hrest_le_cur
    rw [hx0_0, hx1_key]; sym_steps to 0x0dc
    have hcur_pack :
        (ptsToU64 (E.rb.sp - 224#64 + 168#64) .full (E.rb.sp - 224#64 + 32#64) ∗
         ptsToU64 (E.rb.sp - 224#64 + 32#64) .full (curPtr + BitVec.ofNat 64 k) ∗
         ptsToU64 (E.rb.sp - 224#64 + 32#64 + 8#64) .full (BitVec.ofNat 64 (curBs.length - k))) ⊢
        ProstBufCursorOwn (E.rb.sp - 224#64 + 168#64) (E.rb.sp - 224#64 + 32#64)
          (E.slicePtr + BitVec.ofNat 64 (E.bs.length - rest.length)) rest := by
      rw [hptr_eq, ← hrest_len]; exact pure_sepConj_intro_left ⟨hc168, hc32, E.drop_bd hrest_le⟩ Entails.rfl
    apply reaches_perm_from_2nd
    · exact idkp_dispatch_pool_at_dc E key st s curBs rest hcur_pos hcur_le hd_cur hdec hinv
        hs_inv (idkpSavedRegsLoop_step hs_c) rfl hih
    · dsimp only [IdkpLoopState, IdkpSavedArea, Deser2State.Heap]; rw [hsplit]; sep_rw [hcur_pack]; sep_frame
  | none =>
    dsimp only; sym_open_inv as ⟨padBs, pa, sa, hx0_1, hpad40, hpa_le, hsa_le⟩
    have hne : curBs ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hnone : IdentityKeyPairStructure.decode E.bs = none :=
      hinv.trans (decodeLoop_step_key_none _ hne (by simp [decodeKey, decodeVarint_none_of_varintSlow_none hvs]))
    have hbox := prostDecodeErrInner_to_box4 (MallocngBlock E.γ) (callRetRegs hcs_c).x1 (c := 0) []
      (prostKindNonOwning_of_word padBs hpad40 (k := 1) (by decide) rfl) (by decide)
    refine Reaches.mono_pre (by sep_rw [hbox]; exact Entails.rfl) ?_
    rw [hx0_1, show (E.rb.sp - 224#64 + 32#64) + 8#64 = E.rb.sp - 224#64 + 40#64 by bv_omega, E.post_err hnone]
    dsimp only [ptsToU64]; sym_steps to 0x25c
    have hm72 := m72_phys_eq; have hf := idkpFieldsCap_to_own E.γ (E.rb.sp - 224#64) s st
    refine idkp_forget_cur3 (E.rb.sp - 224#64) _ _ hsp224_bd (by sep_frame; exact Entails.rfl) ?_
    apply reaches_perm_from_2nd
    · exact E.err_25c _ st pa sa (by omega) (by omega) (idkpSavedRegsX24_step hs_c.2) rfl
    · dsimp only [IdkpSavedArea]; rw [hsplit, E.m_block, E.m_heap]; sep_rw [hf]; sep_frame

/-! ## 4. Main Decode Loop (`+0x07c`) by Strong Induction -/

private theorem idkp_loop_step_pool_at_7c {r : MachineRegs}
    (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx)
    (st : IdentityKeyPairStructure) (s : Deser2State) (curBs : List (BitVec 8))
    (hcur_pos : 1 ≤ curBs.length) (hcur_le : curBs.length ≤ E.bs.length)
    (hd_cur : curBs = E.bs.drop (E.bs.length - curBs.length))
    (hinv : IdentityKeyPairStructure.decode E.bs =
      decodeFieldsLoop IdentityKeyPairStructure.mergeField curBs.length st curBs)
    (hs_inv : s.Inv curBs.length) (hs : IdkpSavedRegsLoop E.rb r)
    (hx23 : r.x23 = (E.rb.sp - 224#64) + 32#64) (hx22 : r.x22 = (E.rb.sp - 224#64) + 40#64)
    (hx2 : r.x2 = BitVec.ofNat 64 curBs.length) (hih : IdkpDeserLoopIH E curBs.length) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x07c#64)
      (IdkpLoopState E r st s curBs) E.post := by
  have hcode := E.hcode
  match hcons : curBs with
  | [] => simp at hcur_pos
  | b0 :: rest0 =>
    have hsplit := ptsTo_split_at_drop (dq := E.dqSlice) E.hs_bd hcur_le hd_cur
    let curPtr := E.slicePtr + BitVec.ofNat 64 (E.bs.length - (b0 :: rest0).length)
    dsimp only [IdkpLoopState, IdkpSavedArea]
    sym_open_inv [ProstBufCursorOwn] as ⟨hc168, hc32, hcData⟩
    have hsplit_head : ptsTo curPtr E.dqSlice (b0 :: rest0) =
        (ptsTo curPtr E.dqSlice [b0] ∗ ptsTo (curPtr + 1#64) E.dqSlice rest0) := by
      have h := Carbon.ptsTo_append (addr := curPtr) (dq := E.dqSlice) (bs1 := [b0]) (bs2 := rest0)
        (by simp at hcData ⊢; omega)
      rwa [show ([b0] : List (BitVec 8)).length = 1 from rfl] at h
    conv => arg 3; arg 2; arg 1; rw [show r = { r with
        x2 := BitVec.ofNat 64 (b0 :: rest0).length, x19 := E.rb.x8,
        x21 := (E.rb.sp - 224#64) + 48#64, x22 := (E.rb.sp - 224#64) + 40#64,
        x23 := (E.rb.sp - 224#64) + 32#64, x24 := speTagBaseWord + 9#64,
        x29 := (E.rb.sp - 224#64) + 144#64, sp := E.rb.sp - 224#64 } by
      rcases hs with ⟨h21, h24, hsp, h29, h19, _⟩; cases r; dsimp at *; subst hx2 hx22 hx23 h21 h24 hsp h29 h19; rfl]
    rw [show (E.rb.sp - 224#64 + 32#64) + 8#64 = E.rb.sp - 224#64 + 40#64 by bv_omega,
        hsplit, hsplit_head]
    dsimp only [ptsToU64]
    have hcur_same := idkp_cur_pack (E.rb.sp - 224#64) curPtr (b0 :: rest0) hc168 hc32 hcData
    sym_steps; sym_branch hb7
    · sym_steps; sym_branch hhi10
      · have hgt10 : 10#64 < BitVec.ofNat 64 (b0 :: rest0).length := by simpa using hhi10
        have := E.hbs_cap
        rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 10 < 2 ^ 64),
          Nat.mod_eq_of_lt (by unfold FILE_CAP at this; omega)] at hgt10
        apply reaches_perm_from_2nd
        · exact idkp_key_slice_pool_at_a8 E st s (b0 :: rest0) hcur_pos hcur_le hd_cur
            ⟨by simp, Or.inl (by omega)⟩ hinv hs_inv (idkpSavedRegsLoop_step hs) rfl rfl rfl rfl hih
        · dsimp only [IdkpLoopState, IdkpSavedArea]; rw [hsplit, hsplit_head]; sep_rw [hcur_same]; sep_frame
      · have hneL : (b0 :: rest0) ≠ [] := by simp
        obtain ⟨pLast, hpLast_eq, hsplit_last⟩ :=
          ptsTo_split_last_at_m1 curPtr E.dqSlice (b0 :: rest0) hneL
            (by have := E.hbs_cap; unfold FILE_CAP at this; omega) hcData
        have hpLast_x8a : curPtr + BitVec.ofNat 64 (b0 :: rest0).length = pLast + 1#64 := by
          rw [← hpLast_eq, BitVec.sub_add_cancel]
        have hpLast_x8b :
            E.slicePtr + BitVec.ofNat 64 (E.bs.length - (rest0.length + 1) + (rest0.length + 1)) = pLast + 1#64 := by
          rw [← hpLast_x8a]; dsimp only [curPtr, List.length_cons]
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ← Nat.add_mod]
        have hmerge_last : (ptsTo curPtr E.dqSlice [b0] ∗ ptsTo (curPtr + 1#64) E.dqSlice rest0) ⊢
            ptsTo curPtr E.dqSlice (b0 :: rest0).dropLast ∗ ptsTo pLast E.dqSlice [(b0 :: rest0).getLast hneL] := by
          rw [← hsplit_head, ← hsplit_last]; exact Entails.rfl
        refine Reaches.mono_pre
          (sepConj_mono_right ctx (sepConj_mono_right (regsOwn _) (by sep_rw [hmerge_last]; exact Entails.rfl))) ?_
        sym_step
        conv => arg 3; arg 2; arg 1; simp only [hpLast_x8a, hpLast_x8b]
        sym_steps; sym_branch hlast7
        · apply reaches_perm_from_2nd
          · exact idkp_key_slow_pool_at_130 E st s (b0 :: rest0)
              hcur_pos hcur_le hd_cur hinv hs_inv (idkpSavedRegsLoop_step hs) hih
          · dsimp only [IdkpLoopState, IdkpSavedArea]; rw [hsplit, hsplit_last]; sep_rw [hcur_same]; sep_frame
        · apply reaches_perm_from_2nd
          · exact idkp_key_slice_pool_at_a8 E st s (b0 :: rest0) hcur_pos hcur_le hd_cur
              ⟨hneL, Or.inr (by simpa [signExtend32_ze64_bit31] using hlast7)⟩
              hinv hs_inv (idkpSavedRegsLoop_step hs) rfl rfl rfl rfl hih
          · dsimp only [IdkpLoopState, IdkpSavedArea]; rw [hsplit, hsplit_last]; sep_rw [hcur_same]; sep_frame
    · have hdec1 : decodeVarint (b0 :: rest0) = some (b0.signExtend 64, rest0) :=
        decodeVarint_cons_bit7_false (by simpa [signExtend64_bit63] using hb7)
      sym_step; sym_step; sym_step; sym_step; sym_step
      have hsub1 : E.bs.length - (rest0.length + 1) + 1 = E.bs.length - rest0.length := by simp at hcur_le; omega
      have hlen1 : BitVec.ofNat 64 (rest0.length + 1) - 1#64 = BitVec.ofNat 64 rest0.length := by
        have h1 : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
        rw [h1, bv64_ofNat_sub (by omega) (by have := E.hbs_cap; unfold FILE_CAP at this; simp at hcur_le; omega)]; simp
      have hcp := idkp_cur_pack (E.rb.sp - 224#64)
        (E.slicePtr + BitVec.ofNat 64 (E.bs.length - rest0.length)) rest0 hc168 hc32 (E.drop_bd (by simp at hcur_le; omega))
      apply reaches_perm_from_2nd
      · exact idkp_dispatch_pool_at_dc E (b0.signExtend 64) st s (b0 :: rest0) rest0
          hcur_pos hcur_le hd_cur hdec1 hinv hs_inv (idkpSavedRegsLoop_step hs) rfl hih
      · dsimp only [IdkpLoopState, IdkpSavedArea]; rw [hsplit, hsplit_head, hsub1, hlen1]; sep_rw [hcp]; sep_frame

private theorem idkp_loop_pool_at_7c (E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx) :
    ∀ (curBs : List (BitVec 8)) (r : MachineRegs) (st : IdentityKeyPairStructure) (s : Deser2State),
      1 ≤ curBs.length → curBs.length ≤ E.bs.length → curBs = E.bs.drop (E.bs.length - curBs.length) →
      IdentityKeyPairStructure.decode E.bs = decodeFieldsLoop IdentityKeyPairStructure.mergeField curBs.length st curBs →
      s.Inv curBs.length → IdkpSavedRegsLoop E.rb r →
      r.x23 = (E.rb.sp - 224#64) + 32#64 → r.x22 = (E.rb.sp - 224#64) + 40#64 →
      r.x2 = BitVec.ofNat 64 curBs.length →
      Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x07c#64)
        (IdkpLoopState E r st s curBs) E.post := by
  have hrec : ∀ (n : Nat) (curBs : List (BitVec 8)), curBs.length = n →
      ∀ (r : MachineRegs) (st : IdentityKeyPairStructure) (s : Deser2State),
      1 ≤ curBs.length → curBs.length ≤ E.bs.length → curBs = E.bs.drop (E.bs.length - curBs.length) →
      IdentityKeyPairStructure.decode E.bs = decodeFieldsLoop IdentityKeyPairStructure.mergeField curBs.length st curBs →
      s.Inv curBs.length → IdkpSavedRegsLoop E.rb r →
      r.x23 = (E.rb.sp - 224#64) + 32#64 → r.x22 = (E.rb.sp - 224#64) + 40#64 →
      r.x2 = BitVec.ofNat 64 curBs.length →
      Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x07c#64)
        (IdkpLoopState E r st s curBs) E.post := fun n =>
    Nat.strongRecOn n fun n ih curBs hlen r st s hpos hle hd hinv hs_inv hs hx23 hx22 hx2 =>
      idkp_loop_step_pool_at_7c E st s curBs hpos hle hd hinv hs_inv hs hx23 hx22 hx2
        (fun nextBs r' st' s' hlt => ih nextBs.length (by subst hlen; exact hlt) nextBs rfl r' st' s')
  intro curBs; exact hrec curBs.length curBs rfl

end PoolLoop

/-! ## 5. Top-Level Pooled `P002` `IdentityKeyPair::try_from` Contracts -/

private theorem reaches_pull_exists {α : Type} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {Φ : α → SepProp} {R : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ a, Reaches onExit pc (ctx ∗ regsOwn r ∗ (Φ a ∗ R)) post) :
    Reaches onExit pc ((∃ₛ a, Φ a) ∗ (ctx ∗ regsOwn r ∗ R)) post := by
  rw [Carbon.sepExists_sepConj_left]
  exact Reaches.exists_left fun a => Reaches.mono_pre (by sep_perm) (hk a)

private theorem reaches_with_stack_cap {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {cap : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hk : cap ≤ rb.sp.toNat → Reaches onExit pc (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R) post := by
  have hsb : StackBelow rb.sp cap ⊢ ⌜cap ≤ rb.sp.toNat⌝ ∗ StackBelow rb.sp cap := by
    unfold StackBelow
    exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)
  exact Reaches.mono_pre (by sep_rw [hsb]; sep_perm) (Reaches.pure_left hk)

theorem identity_key_pair_try_from_pool_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail codecPhys codecSlots stackNeed : Nat)
    (hpn : KEY_CODEC_POOL_PHYS ≤ codecPhys)
    (hsn : KEY_CODEC_POOL_SLOTS ≤ codecSlots)
    (hst : 224 + prostDecodeSubStack
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id := by decide)
    (hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none := by decide) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.atomAddr identityKeyPairTryFromAtom.id) ctx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots stackNeed) := by
  intro m
  apply AbiCallOk.of_exact_stack; intro rb hsp
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  dsimp only [identityKeyPairTryFromSpec]
  refine reaches_with_stack_cap fun hsp_cap => ?_
  sym_open_inv as ⟨hx8, hx0, hx1, hsret_bd, hs_bd, hbs_cap, hpa_need, hsa_need⟩
  subst hx8
  conv => arg 3; arg 2; arg 1; rw [show rb = { rb with x0 := slicePtr, x1 := BitVec.ofNat 64 bs.length } by
    cases rb; dsimp at hx0 hx1; subst hx0 hx1; rfl]
  sym_stack_alloc 224
  have hsp224_bd := idkp_sub224_bound rb (stackNeed - 224) (by omega)
  rw [show ptsToUninit (rb.sp - 224#64) 224 = ptsToUninit (rb.sp - 224#64 + 0#64) (224 - 0) by rw [BitVec.add_zero],
    idkp_uninit_split (rb.sp - 224#64) 0 32 224 (by omega) hsp224_bd,
    idkp_uninit_split (rb.sp - 224#64) 32 16 224 (by omega) hsp224_bd,
    idkp_uninit_split (rb.sp - 224#64) 48 16 224 (by omega) hsp224_bd,
    idkp_uninit_split (rb.sp - 224#64) 64 16 224 (by omega) hsp224_bd,
    idkp_uninit_split (rb.sp - 224#64) 80 16 224 (by omega) hsp224_bd,
    idkp_uninit_split (rb.sp - 224#64) 96 48 224 (by omega) hsp224_bd,
    idkp_uninit_split (rb.sp - 224#64) 144 16 224 (by omega) hsp224_bd,
    idkp_uninit_split (rb.sp - 224#64) 160 8 224 (by omega) hsp224_bd,
    idkp_uninit_split (rb.sp - 224#64) 168 8 224 (by omega) hsp224_bd,
    idkp_uninit_split (rb.sp - 224#64) 176 16 224 (by omega) hsp224_bd,
    idkp_uninit_split (rb.sp - 224#64) 192 16 224 (by omega) hsp224_bd, BitVec.add_zero]
  sym_steps; sym_branch hempty
  · have hnil : bs = [] := List.eq_nil_of_length_eq_zero
      ((ofNat64_eq_zero_iff (by unfold FILE_CAP at hbs_cap; omega)).mp hempty)
    subst hnil; simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
    refine idkp_reaches_forget (rb.sp - 224#64 + 32#64) _ 16 rfl (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 48#64) _ 16 rfl (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 64#64) _ 16 rfl (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 80#64) _ 16 rfl (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 168#64) _ 8 rfl (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rInit
    apply reaches_perm_from_2nd
    · exact idkp_empty_at_144 m slicePtr dqSlice []
        (physAvail - codecPhys) (slotsAvail - codecSlots) stackNeed rb physAvail slotsAvail
        hsp hsp_cap hst hsret_bd rfl (by omega) (by omega)
        hpl hcore hrt hm hlog hlog_align hlog_bnd ⟨rfl, rfl, rfl, rfl, {}⟩ rfl
    · dsimp only [IdkpSavedArea]
      rw [show ptsToUninit (rb.sp - 224#64) 144 = ptsToUninit (rb.sp - 224#64 + 0#64) (144 - 0) by rw [BitVec.add_zero],
        idkp_uninit_split (rb.sp - 224#64) 0 32 144 (by omega) (by omega),
        idkp_uninit_split (rb.sp - 224#64) 32 16 144 (by omega) (by omega),
        idkp_uninit_split (rb.sp - 224#64) 48 16 144 (by omega) (by omega),
        idkp_uninit_split (rb.sp - 224#64) 64 16 144 (by omega) (by omega),
        idkp_uninit_split (rb.sp - 224#64) 80 16 144 (by omega) (by omega), BitVec.add_zero]; sep_frame
  · have hpos : 1 ≤ bs.length := by
      by_contra hc; have h0 : bs.length = 0 := by omega
      simp [h0] at hempty
    sym_steps to 0x07c
    have hze1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
    simp only [hze1]
    have hp32 := ptsToU64_pair_eq (rb.sp - 224#64 + 32#64) slicePtr (BitVec.ofNat 64 bs.length)
    have hp48 := ptsToU64_pair_eq (rb.sp - 224#64 + 48#64) 0#64 1#64
    have hp64 := ptsToU64_pair_eq (rb.sp - 224#64 + 64#64) 0#64 0#64
    have hp80 := ptsToU64_pair_eq (rb.sp - 224#64 + 80#64) 1#64 0#64
    rw [show (rb.sp - 224#64 + 64#64) + 8#64 = rb.sp - 224#64 + 72#64 by bv_omega] at hp64
    rw [show (rb.sp - 224#64 + 80#64) + 8#64 = rb.sp - 224#64 + 88#64 by bv_omega] at hp80
    have hv_empty : ∀ p : BitVec 64, p.toNat + 24 ≤ 2 ^ 64 →
        (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
        RustVecU8CapOwn (MallocngBlock γ) p .full 0 [] := fun p hp24 => by
      simpa using pack_rustVecU8CapOwn (MallocngBlock γ) p 1#64 0 [] hp24
        (Nat.le_refl 0) (by decide) (by decide) (by decide)
    have hv1 := hv_empty (rb.sp - 224#64 + 48#64) (sp0_off_bd hsp224_bd (by decide))
    have hv2 := hv_empty (rb.sp - 224#64 + 72#64) (sp0_off_bd hsp224_bd (by decide))
    rw [show (rb.sp - 224#64 + 48#64) + 16#64 = rb.sp - 224#64 + 64#64 by bv_omega] at hv1
    rw [show (rb.sp - 224#64 + 72#64) + 8#64 = rb.sp - 224#64 + 80#64 by bv_omega,
        show (rb.sp - 224#64 + 72#64) + 16#64 = rb.sp - 224#64 + 88#64 by bv_omega] at hv2
    have hcur_pack :
        (ptsTo (rb.sp - 224#64 + 168#64) .full (leBytes64 (rb.sp - 224#64 + 32#64)) ∗
         ptsToU64 (rb.sp - 224#64 + 32#64) .full slicePtr ∗
         ptsToU64 (rb.sp - 224#64 + 32#64 + 8#64) .full (BitVec.ofNat 64 bs.length)) ⊢
        ProstBufCursorOwn (rb.sp - 224#64 + 168#64) (rb.sp - 224#64 + 32#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - bs.length)) bs := by
      rw [Nat.sub_self, show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
      exact pure_sepConj_intro_left ⟨sp0_off_bd hsp224_bd (by decide), sp0_off_bd hsp224_bd (by decide), hs_bd⟩ Entails.rfl
    have hhp : m.Heap physAvail slotsAvail = MallocngHeapPAt .gib2 Gib2IfacePred γ pl physAvail slotsAvail := rfl
    have hent := enter_deser2 γ pl (physAvail := physAvail) (slotsAvail := slotsAvail)
      (paFloor := (physAvail - codecPhys) + 4081344) (saFloor := (slotsAvail - codecSlots) + 300)
      (by unfold KEY_CODEC_POOL_PHYS at hpn; omega) (by unfold KEY_CODEC_POOL_SLOTS at hsn; omega)
    rw [hhp]
    refine Reaches.mono_pre (by sep_rw [hent]; exact Entails.rfl) ?_
    refine reaches_pull_exists fun gid0 => ?_
    sym_bind_regs rLoop
    let E : IdkpPoolEnv (onExit := onExit) (pl := pl) ctx :=
      ⟨hplM, muslDeps, auxvPtr, pairs, randPtr, rand16, secureByte, γ,
       slicePtr, dqSlice, bs, physAvail - codecPhys, slotsAvail - codecSlots, stackNeed, rb,
       hsp, hsp_cap, hst, hsret_bd, hs_bd, hbs_cap,
       hpl, halloc, hcore, hcodecs, hrt, hm, hlog, hlog_align, hlog_bnd,
       hwire, hwireMod, hwireCtx, hslowCode, hslowSym, hslowVen⟩
    apply reaches_perm_from_2nd
    · exact idkp_loop_pool_at_7c E bs rLoop IdentityKeyPairStructure.empty (Deser2State.init gid0)
        hpos (Nat.le_refl _) (by rw [Nat.sub_self]; rfl) rfl
        (Deser2State.init_inv gid0 (by unfold FILE_CAP at hbs_cap; omega))
        ⟨rfl, rfl, rfl, rfl, rfl, {}⟩ rfl rfl rfl
    · dsimp only [IdkpLoopState, E, IdkpSavedArea, IdkpFieldsCapOwn, IdentityKeyPairStructure.empty, Deser2State.init]
      rw [hp32, hp48, hp64, hp80]; sep_rw [hv1]; sep_rw [hv2]; sep_rw [hcur_pack]; sep_frame

theorem identity_key_pair_try_from_pool_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail codecPhys codecSlots stackNeed : Nat)
    (hpn : KEY_CODEC_POOL_PHYS ≤ codecPhys)
    (hsn : KEY_CODEC_POOL_SLOTS ≤ codecSlots)
    (hst : 224 + prostDecodeSubStack
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id := by decide)
    (hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none := by decide) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) ctx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots stackNeed) := by
  intro m
  rw [show identityKeyPairTryFromSym =
      "_RNvXs1_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB5_15IdentityKeyPairINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from" from rfl,
    hpl.sym_52]
  exact identity_key_pair_try_from_pool_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ sretPtr slicePtr dqSlice bs physAvail slotsAvail codecPhys codecSlots stackNeed
    hpn hsn hst hpl halloc hcore hcodecs hrt hm hlog hlog_align hlog_bnd
    hwire hwireMod hwireCtx hslowCode hslowSym hslowVen

/-- Direct-postcondition `AbiSpec` matching `Cli.StoresSpecs.identityKeyPairTryFromSpec`'s layout
at `stackNeed := 32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))`
and arbitrary `(codecPhys, codecSlots)`. -/
@[expose] def identityKeyPairTryFromDirectSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail codecPhys codecSlots : Nat) : AbiSpec where
  stackNeed := 32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length ≤ FILE_CAP ∧ codecPhys ≤ physAvail ∧ codecSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 72 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    IdentityKeyPairResultOwn m.Block sretPtr (tryFromIdentityKeyPair bs) ∗
    ptsTo slicePtr dqSlice bs ∗
    m.Heap (physAvail - codecPhys) (slotsAvail - codecSlots)

@[simp] theorem identityKeyPairTryFromDirectSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (pa sa cp cs : Nat) :
    (identityKeyPairTryFromDirectSpec m sretPtr slicePtr dq bs pa sa cp cs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem identityKeyPairTryFromDirectSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (pa sa cp cs : Nat) :
    (identityKeyPairTryFromDirectSpec m sretPtr slicePtr dq bs pa sa cp cs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem identity_key_pair_try_from_pool_32k_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail codecPhys codecSlots : Nat)
    (hpn : KEY_CODEC_POOL_PHYS ≤ codecPhys)
    (hsn : KEY_CODEC_POOL_SLOTS ≤ codecSlots)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx
      (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ))
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hslowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hslowSym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id := by decide)
    (hslowVen : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none := by decide) :
    let m := mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) ctx
      (identityKeyPairTryFromDirectSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) := by
  intro m
  have hst : 224 + prostDecodeSubStack m ≤
      32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) := by
    unfold prostDecodeSubStack; simp only [Nat.max_def]; split <;> split <;> split <;> omega
  have hok := identity_key_pair_try_from_pool_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ sretPtr slicePtr dqSlice bs physAvail slotsAvail codecPhys codecSlots _
    hpn hsn hst hpl halloc hcore hcodecs hrt hm hlog hlog_align hlog_bnd
    hwire hwireMod hwireCtx hslowCode hslowSym hslowVen
  dsimp only at hok
  refine AbiCallOk.conseq
    (spec := identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail codecPhys codecSlots _)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_) hok
  dsimp only [identityKeyPairTryFromSpec, identityKeyPairTryFromDirectSpec]
  refine sepExists_elim fun pa => sepExists_elim fun sa => ?_
  apply pure_sepConj_elim_left; rintro ⟨hpa, hsa⟩
  exact sepConj_mono_right _ (sepConj_mono_right _ (m.Heap_mono hpa hsa))

end LibsignalBinary.Proofs.Protocol.PoolAlloc4f4
