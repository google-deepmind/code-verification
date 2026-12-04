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
public import LibsignalBinary.Proofs.Protocol.CodecsProst4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify4a -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Proofs.Protocol.CoreVerify3b

/-!
# `P002` `IdentityKeyPair::try_from` Key Decode & Tag Dispatch (`Protocol.CoreVerify4b`)

Proves the `+0x0dc` tag/wire-type dispatcher, the `+0x0a8` `decode_varint_slice` path, and the
`+0x130` `decode_varint_slow` path for `IdentityKeyPair::try_from` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CoreVerify4b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepPersistent SepProp
  ptsTo ptsToU64 ptsToUninit regsOwn pure_sepConj_intro_left
)
open Carbon.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeKey decodeVarint)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open CryptoVerification.RecordCodecs (IdentityKeyPairStructure decodeFieldsLoop skipUnknown)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolPlacementCore maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProstDecodeErrorBoxOwn ProstDecodeErrorInnerOwn RustVecU8Own speTagBaseWord
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  DecodeVarintSlowPost MaxLogOffCtx ProtocolExtWire SliceRefOwn
  decodeVarintSlowCallSpec_frameX16 decodeVarintSlowCallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn ProstDecodeErr0Own ProtocolProstPrimitives
  decodeVarintSliceSpec_frameX16 decodeVarintSliceSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsProst4 (DecodeVarintSlowOk)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (FILE_CAP)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey2 (
  bv64_ofNat_sub cursor_advance_bound cursor_chain_ptr
  decodeLoop_step_key_none decodeLoop_step_key_some
  decodeVarintAux_suffix decodeVarint_none_of_varintSlow_none
  drop_chain ikp_mergeField_some_suffix key_and7_toNat lsr_w_3_toNat
  prostCost72_bounds prostDecodeErr0Own_to_box4 prostDecodeErrInner_to_box4
  prostDecodeSubStack prostDecodeSubStack_bounds prostKindNonOwning_of_word
  prostLoopPhys prostLoopSlots ptsTo_split_at_drop suffix_of_drop_k
  varintSlow_some_iff wireType_ofNat_of_ge6 wireType_ofNat_of_lt6
)
open LibsignalBinary.Proofs.Protocol.CoreVerify3a (
  IdentityKeyPairResultOwn IdkpFieldsStackOwn IdkpPost IdkpSavedArea
  IdkpSavedRegsLoop identityKeyPairTryFromAtom
  idkpSavedRegsLoop_after_call idkpSavedRegsLoop_step idkpSavedRegsX24_step
  idkp_off_eq idkp_reaches_forget idkp_sub224_align16 idkp_sub224_bound
  idkp_uninit_split reaches_perm_from_2nd tryFromIdentityKeyPair
)
open LibsignalBinary.Proofs.Protocol.CoreVerify3b (
  idkp_err_at_25c idkp_from_at_230 idkp_from_at_23c idkp_from_at_248
)
open LibsignalBinary.Proofs.Protocol.CoreVerify4a (
  IdkpLoopIH idkp_err_of_decode_none idkp_loop_cost72_err
  idkp_skip_at_11c idkp_tag1_at_108 idkp_tag2_at_5c
)

attribute [local simp]
  decodeVarintSliceSpec_frameX16 decodeVarintSliceSpec_frameX30
  decodeVarintSlowCallSpec_frameX16 decodeVarintSlowCallSpec_frameX30

attribute [local irreducible]
  prostDecodeSubStack decodeFieldsLoop RustVecU8Own IdentityKeyPairResultOwn
  ProstDecodeErr0Own ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn

private def callRetRegs {r1 r2 : MachineRegs} (_ : CalleeSavedPreserved r1 r2) : MachineRegs := r2

private theorem lsr32_bne_zero_iff {key : BitVec 64} :
    (key >>> 32 != 0#64) = true ↔ 2 ^ 32 ≤ key.toNat := by
  rw [bne_iff_ne]; bv_omega

private theorem bv32_eq_ofNat_iff (v : BitVec 32) (k : Nat) (hk : k < 2 ^ 32) :
    v = BitVec.ofNat 32 k ↔ v.toNat = k := by
  constructor
  · intro h; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  · intro h; exact BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk])

private theorem trunc32_ze64 (v : BitVec 32) : (BitVec.zeroExtend 64 v).truncate 32 = v := by
  bv_omega

private theorem ubfm64_lsr32_eq (key : BitVec 64) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then key >>> 32
     else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then key.sshiftRight 32
     else key >>> 32 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = key >>> 32 := rfl

private theorem ubfm32_lsr3_eq (key : BitVec 64) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
           BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 key) >>> 3))
         else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
           BitVec.zeroExtend 64 ((BitVec.truncate 32 key).sshiftRight 3)
         else
           BitVec.zeroExtend 64
             (BitVec.truncate 32
               (BitVec.zeroExtend 64 (BitVec.truncate 32 key) >>> 3 &&&
                 BitVec.ofNat 64 (Nat.shiftLeft 1 29 - 1))))) =
      BitVec.zeroExtend 64 ((key.truncate 32) >>> 3) := by
  change BitVec.zeroExtend 64
    (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 key) >>> 3)))) = _
  bv_omega

private theorem decodeKey_of_ge32 {bs rest : List (BitVec 8)} {key : BitVec 64}
    (hdec : decodeVarint bs = some (key, rest)) (hge : 2 ^ 32 ≤ key.toNat) :
    decodeKey bs = none := by
  unfold decodeKey; simp only [hdec, hge, ↓reduceIte]

private theorem decodeKey_of_wt_none {bs rest : List (BitVec 8)} {key : BitVec 64}
    (hdec : decodeVarint bs = some (key, rest)) (hlt : key.toNat < 2 ^ 32)
    (hwt : WireType.ofNat? (key.toNat % 8) = none) :
    decodeKey bs = none := by
  have hng : ¬ (2 ^ 32 ≤ key.toNat) := by omega
  unfold decodeKey; simp only [hdec, hng, ↓reduceIte, hwt]

private theorem decodeKey_of_tag0 {bs rest : List (BitVec 8)} {key : BitVec 64} {wt : WireType}
    (hdec : decodeVarint bs = some (key, rest)) (hlt : key.toNat < 2 ^ 32)
    (hwt : WireType.ofNat? (key.toNat % 8) = some wt) (ht0 : key.toNat / 8 < 1) :
    decodeKey bs = none := by
  have hng : ¬ (2 ^ 32 ≤ key.toNat) := by omega
  unfold decodeKey; simp only [hdec, hng, ↓reduceIte, hwt, ht0]

private theorem decodeKey_of_valid {bs rest : List (BitVec 8)} {key : BitVec 64}
    {wt : WireType} {tag : Nat}
    (hdec : decodeVarint bs = some (key, rest)) (hlt : key.toNat < 2 ^ 32)
    (hwt : WireType.ofNat? (key.toNat % 8) = some wt)
    (ht_pos : ¬ (key.toNat / 8 < 1)) (ht_eq : tag = key.toNat / 8) :
    decodeKey bs = some ((tag, wt), rest) := by
  have hng : ¬ (2 ^ 32 ≤ key.toNat) := by omega
  subst ht_eq; unfold decodeKey; simp only [hdec, hng, ↓reduceIte, hwt, ht_pos]

/-! ## 1. Key Wire-Type & Tag Dispatcher (`+0x0dc..+0x104`) -/

private theorem idkp_forget_cursor_to_err {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (pc : BitVec 64)
    (slicePtr restPtr : BitVec 64) (st : IdentityKeyPairStructure)
    (dqSlice : Dfrac) (bs rest : List (BitVec 8))
    (paCur saCur physMin slotsMin stackCap : Nat) (rb : MachineRegs)
    (hsp_cap : stackCap ≤ rb.sp.toNat) (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap)
    (hk : Reaches onExit pc
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 48 ∗
        IdkpFieldsStackOwn m.Block (rb.sp - 224#64) st ∗
        ptsToUninit (rb.sp - 224#64 + 96#64) 48 ∗
        ptsToUninit (rb.sp - 224#64 + 168#64) 8 ∗
        ptsToUninit rb.x8 72 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (.error .invalidProtobufEncoding)
        physMin slotsMin stackCap rb)) :
    Reaches onExit pc
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 32 ∗
        ProstBufCursorOwn (rb.sp - 224#64 + 168#64) (rb.sp - 224#64 + 32#64) restPtr rest ∗
        IdkpFieldsStackOwn m.Block (rb.sp - 224#64) st ∗
        ptsToUninit (rb.sp - 224#64 + 96#64) 48 ∗
        ptsToUninit rb.x8 72 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (.error .invalidProtobufEncoding)
        physMin slotsMin stackCap rb) := by
  have hsp224_bd := idkp_sub224_bound rb (stackCap - 224) (by omega)
  sym_open_inv [ProstBufCursorOwn] as ⟨_, _, _⟩
  rw [show (rb.sp - 224#64 + 32#64) + 8#64 = rb.sp - 224#64 + 40#64 by bv_omega]
  dsimp only [ptsToU64]
  refine idkp_reaches_forget (rb.sp - 224#64 + 168#64) (leBytes64 (rb.sp - 224#64 + 32#64)) 8 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine idkp_reaches_forget (rb.sp - 224#64 + 32#64) (leBytes64 restPtr) 8 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine idkp_reaches_forget (rb.sp - 224#64 + 40#64) (leBytes64 (BitVec.ofNat 64 rest.length)) 8 rfl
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
  apply reaches_perm_from_2nd hk
  rw [hm48]; sep_frame

theorem idkp_dispatch_at_dc {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (slicePtr key : BitVec 64)
    (st : IdentityKeyPairStructure) (dqSlice : Dfrac) (bs curBs rest : List (BitVec 8))
    (paCur saCur physMin slotsMin stackCap : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp_cap : stackCap ≤ rb.sp.toNat) (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap)
    (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64) (hs_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ FILE_CAP)
    (hcur_pos : 1 ≤ curBs.length) (hcur_le : curBs.length ≤ bs.length)
    (hd_cur : curBs = bs.drop (bs.length - curBs.length))
    (hdec : decodeVarint curBs = some (key, rest))
    (hinv : IdentityKeyPairStructure.decode bs =
      decodeFieldsLoop IdentityKeyPairStructure.mergeField curBs.length st curBs)
    (hpa : physMin + prostLoopPhys curBs.length ≤ paCur)
    (hsa : slotsMin + prostLoopSlots curBs.length ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m)
    (hs : IdkpSavedRegsLoop rb r) (hx20 : r.x20 = key)
    (hih : IdkpLoopIH ctx m slicePtr dqSlice bs physMin slotsMin stackCap rb curBs.length) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x0dc#64)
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
  have hne : curBs ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨k, hk1, hkle, hdrop_k⟩ := decodeVarintAux_suffix curBs 0 0 key rest hdec
  have hrest_lt : rest.length + 1 ≤ curBs.length := by rw [hdrop_k, List.length_drop]; omega
  obtain ⟨hrest_le, hd_rest⟩ :=
    drop_chain hcur_le hd_cur (by omega) (suffix_of_drop_k hkle hdrop_k).2
  have hx21_r := hs.1; have hx24_r := hs.2.1; have hsp_r := hs.2.2.1
  have hx29_r := hs.2.2.2.1; have hx19_r := hs.2.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x8, x20 := key, x21 := (rb.sp - 224#64) + 48#64,
      x24 := speTagBaseWord + 9#64, x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx20 hx21_r hx24_r hsp_r hx29_r hx19_r
    subst hx20 hx21_r hx24_r hsp_r hx29_r hx19_r; rfl]
  have hc0 : 0 ≤ 2200000 ∧ 0 ≤ 36 := ⟨by decide, by decide⟩
  obtain ⟨_, _, hpa_p0, hsa_p0, hpa_m0, hsa_m0, _, _⟩ := idkp_loop_cost72_err hc0 hpa hsa
  sym_steps; sym_branch hhi32
  · rw [ubfm64_lsr32_eq] at hhi32
    have hge32 : 2 ^ 32 ≤ key.toNat := lsr32_bne_zero_iff.mp hhi32
    have hdk := decodeKey_of_ge32 hdec hge32
    have hnone : IdentityKeyPairStructure.decode bs = none := by
      rw [hinv, decodeLoop_step_key_none IdentityKeyPairStructure.mergeField hne hdk]
    rw [idkp_err_of_decode_none hnone]
    exact idkp_forget_cursor_to_err m _ slicePtr _ st dqSlice bs rest paCur saCur
      physMin slotsMin stackCap rb hsp_cap hstack_sub
      (idkp_from_at_230 m slicePtr dqSlice bs physMin slotsMin stackCap rb st paCur saCur
        hsp hsp_cap hstack_sub hsret_bd hpa_p0 hsa_p0 hpa_m0 hsa_m0
        hpl halloc hcore hrt hm hwire (idkpSavedRegsX24_step hs.2))
  · rw [ubfm64_lsr32_eq] at hhi32
    have hlt32 : key.toNat < 2 ^ 32 := by
      by_contra hc
      have hge : 2 ^ 32 ≤ key.toNat := by omega
      exact absurd ((lsr32_bne_zero_iff (key := key)).mpr hge) (by simp [hhi32])
    sym_steps; sym_branch hwt6
    · have hge6 : 6#64 ≤ (key &&& 0x7#64) := by simpa using hwt6
      have hwt_none : WireType.ofNat? (key.toNat % 8) = none := by
        rw [← key_and7_toNat key]; exact wireType_ofNat_of_ge6 hge6
      have hdk := decodeKey_of_wt_none hdec hlt32 hwt_none
      have hnone : IdentityKeyPairStructure.decode bs = none := by
        rw [hinv, decodeLoop_step_key_none IdentityKeyPairStructure.mergeField hne hdk]
      rw [idkp_err_of_decode_none hnone]
      exact idkp_forget_cursor_to_err m _ slicePtr _ st dqSlice bs rest paCur saCur
        physMin slotsMin stackCap rb hsp_cap hstack_sub
        (idkp_from_at_23c m slicePtr dqSlice bs physMin slotsMin stackCap rb st paCur saCur
          hsp hsp_cap hstack_sub hsret_bd hpa_p0 hsa_p0 hpa_m0 hsa_m0
          hpl halloc hcore hrt hm hwire (idkpSavedRegsX24_step hs.2))
    · have hlt6 : (key &&& 0x7#64) < 6#64 := by
        have hnot : ¬ (6#64 ≤ (key &&& 0x7#64)) := by simpa using hwt6
        rw [BitVec.lt_def]; rw [BitVec.le_def] at hnot
        change (key &&& 0x7#64).toNat < 6; change ¬ (6 ≤ (key &&& 0x7#64).toNat) at hnot; omega
      obtain ⟨wt, hwt_some, hwt_bv⟩ := wireType_ofNat_of_lt6 hlt6
      rw [key_and7_toNat] at hwt_some
      let tag32 : BitVec 32 := (key.truncate 32) >>> 3
      have htag_nat : tag32.toNat = key.toNat / 8 := lsr_w_3_toNat hlt32
      sym_step
      rw [ubfm32_lsr3_eq key]
      sym_branch htag0
      · have ht0_bv : tag32 = 0#32 := by simpa [trunc32_ze64] using htag0
        have ht0 : tag32.toNat = 0 := (bv32_eq_ofNat_iff tag32 0 (by decide)).mp ht0_bv
        have hdk := decodeKey_of_tag0 hdec hlt32 hwt_some (by omega)
        have hnone : IdentityKeyPairStructure.decode bs = none := by
          rw [hinv, decodeLoop_step_key_none IdentityKeyPairStructure.mergeField hne hdk]
        rw [idkp_err_of_decode_none hnone]
        exact idkp_forget_cursor_to_err m _ slicePtr _ st dqSlice bs rest paCur saCur
          physMin slotsMin stackCap rb hsp_cap hstack_sub
          (idkp_from_at_248 m slicePtr dqSlice bs physMin slotsMin stackCap rb st paCur saCur
            hsp hsp_cap hstack_sub hsret_bd hpa_p0 hsa_p0 hpa_m0 hsa_m0
            hpl halloc hcore hrt hm hwire (idkpSavedRegsX24_step hs.2))
      · have ht_ne0_bv : tag32 ≠ 0#32 := by simpa [trunc32_ze64] using htag0
        have ht_ne0 : tag32.toNat ≠ 0 := fun h0 =>
          ht_ne0_bv ((bv32_eq_ofNat_iff tag32 0 (by decide)).mpr h0)
        have hdk := decodeKey_of_valid hdec hlt32 hwt_some (by omega) htag_nat
        have hloop_step := hinv.trans (decodeLoop_step_key_some IdentityKeyPairStructure.mergeField
          (st := st) (fun _ _ _ _ _ _ h => (ikp_mergeField_some_suffix h).1) hdk)
        sym_steps; sym_branch htag2
        · have ht2_bv : tag32 = 2#32 := by simpa [trunc32_ze64] using htag2
          have ht2 : tag32.toNat = 2 := (bv32_eq_ofNat_iff tag32 2 (by decide)).mp ht2_bv
          refine idkp_tag2_at_5c m slicePtr st wt dqSlice bs rest curBs.length
            paCur saCur physMin slotsMin stackCap rb hsp hsp_cap hstack_sub hsret_bd hs_bd hbs_cap
            hrest_lt hrest_le hd_rest ?_ hpa hsa
            hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire hprost
            (idkpSavedRegsLoop_step hs) hwt_bv hih
          rw [hloop_step, ht2]
          cases IdentityKeyPairStructure.mergeField st 2 wt rest with
          | none => rfl
          | some p => obtain ⟨_, _⟩ := p; rfl
        · have ht_ne2_bv : tag32 ≠ 2#32 := by simpa [trunc32_ze64] using htag2
          have ht_ne2 : tag32.toNat ≠ 2 := fun h2 =>
            ht_ne2_bv ((bv32_eq_ofNat_iff tag32 2 (by decide)).mpr h2)
          sym_steps; sym_branch htag_ne1
          · have ht_ne1_bv : tag32 ≠ 1#32 := by simpa [trunc32_ze64] using htag_ne1
            have ht_ne1 : tag32.toNat ≠ 1 := fun h1 =>
              ht_ne1_bv ((bv32_eq_ofNat_iff tag32 1 (by decide)).mpr h1)
            have hmf_skip : IdentityKeyPairStructure.mergeField st tag32.toNat wt rest =
                skipUnknown st tag32.toNat wt rest := by
              unfold IdentityKeyPairStructure.mergeField
              match hm : tag32.toNat with
              | 0 => exact absurd hm ht_ne0
              | 1 => exact absurd hm ht_ne1
              | 2 => exact absurd hm ht_ne2
              | _ + 3 => rfl
            refine idkp_skip_at_11c m slicePtr st wt tag32 dqSlice bs rest curBs.length
              paCur saCur physMin slotsMin stackCap rb hsp hsp_cap hstack_sub hsret_bd hs_bd hbs_cap
              hrest_lt hrest_le hd_rest ?_ hpa hsa
              hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hprost
              (idkpSavedRegsLoop_step hs) hwt_bv rfl hih
            rw [hloop_step, hmf_skip]
            cases skipUnknown st tag32.toNat wt rest with
            | none => rfl
            | some p => obtain ⟨_, _⟩ := p; rfl
          · have ht1_bv : tag32 = 1#32 := by simpa [trunc32_ze64] using htag_ne1
            have ht1 : tag32.toNat = 1 := (bv32_eq_ofNat_iff tag32 1 (by decide)).mp ht1_bv
            refine idkp_tag1_at_108 m slicePtr st wt dqSlice bs rest curBs.length
              paCur saCur physMin slotsMin stackCap rb hsp hsp_cap hstack_sub hsret_bd hs_bd hbs_cap
              hrest_lt hrest_le hd_rest ?_ hpa hsa
              hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire hprost
              (idkpSavedRegsLoop_step hs) hwt_bv hih
            rw [hloop_step, ht1]
            cases IdentityKeyPairStructure.mergeField st 1 wt rest with
            | none => rfl
            | some p => obtain ⟨_, _⟩ := p; rfl

/-! ## 2. `decode_varint_slice` Path (`+0x0a8..+0x0d8` & `+0x33c`) -/

theorem idkp_key_slice_at_a8 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (slicePtr : BitVec 64)
    (st : IdentityKeyPairStructure) (dqSlice : Dfrac) (bs curBs : List (BitVec 8))
    (paCur saCur physMin slotsMin stackCap : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp_cap : stackCap ≤ rb.sp.toNat) (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap)
    (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64) (hs_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ FILE_CAP)
    (hcur_pos : 1 ≤ curBs.length) (hcur_le : curBs.length ≤ bs.length)
    (hd_cur : curBs = bs.drop (bs.length - curBs.length))
    (hcond : ∃ hne : curBs ≠ [], 11 ≤ curBs.length ∨ (curBs.getLast hne).getLsbD 7 = false)
    (hinv : IdentityKeyPairStructure.decode bs =
      decodeFieldsLoop IdentityKeyPairStructure.mergeField curBs.length st curBs)
    (hpa : physMin + prostLoopPhys curBs.length ≤ paCur)
    (hsa : slotsMin + prostLoopSlots curBs.length ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m)
    (hs : IdkpSavedRegsLoop rb r)
    (hx1 : r.x1 = slicePtr + BitVec.ofNat 64 (bs.length - curBs.length))
    (hx2 : r.x2 = BitVec.ofNat 64 curBs.length)
    (hx23 : r.x23 = (rb.sp - 224#64) + 32#64)
    (hx22 : r.x22 = (rb.sp - 224#64) + 40#64)
    (hih : IdkpLoopIH ctx m slicePtr dqSlice bs physMin slotsMin stackCap rb curBs.length) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x0a8#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 32 ∗
        ProstBufCursorOwn (rb.sp - 224#64 + 168#64) (rb.sp - 224#64 + 32#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)) curBs ∗
        IdkpFieldsStackOwn m.Block (rb.sp - 224#64) st ∗
        ptsToUninit (rb.sp - 224#64 + 96#64) 48 ∗
        ptsToUninit rb.x8 72 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (tryFromIdentityKeyPair bs)
        physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hvac := hpl.no_veneers identityKeyPairTryFromAtom.id 0x0ac
  have hsp224_al := idkp_sub224_align16 rb (stackCap - 224) hsp (by omega)
  have hsp224_bd := idkp_sub224_bound rb (stackCap - 224) (by omega)
  have hdvs_st : 80 + 32 + m.mallocStackNeed ≤ stackCap - 224 := by
    have hb := (prostDecodeSubStack_bounds m).1; omega
  rcases idkp_off_eq (rb.sp - 224#64) with ⟨hoff96, hoff104, hoff112, _, _, _, _, _, _, _⟩
  have hc72 := prostCost72_bounds
  have hsret24_bd : (rb.sp - 224#64 + 96#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 96 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 96 < 2 ^ 64)]; omega
  have hcur_bd : (slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)).toNat + curBs.length ≤ 2 ^ 64 := by
    have h := cursor_advance_bound hs_bd (by omega : bs.length - curBs.length ≤ bs.length)
    rwa [show bs.length - (bs.length - curBs.length) = curBs.length by omega] at h
  have hsplit := ptsTo_split_at_drop (dq := dqSlice) hs_bd hcur_le hd_cur
  have hu48_split : ptsToUninit (rb.sp - 224#64 + 96#64) 48 =
      (ptsToUninit (rb.sp - 224#64 + 96#64) 24 ∗ ptsToUninit (rb.sp - 224#64 + 120#64) 24) :=
    idkp_uninit_split (rb.sp - 224#64) 96 24 144 (by omega) (by omega)
  let curPtr := slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)
  dsimp only [IdkpSavedArea, IdkpFieldsStackOwn]
  have hx21_r := hs.1; have hx24_r := hs.2.1; have hsp_r := hs.2.2.1
  have hx29_r := hs.2.2.2.1; have hx19_r := hs.2.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x1 := curPtr, x2 := BitVec.ofNat 64 curBs.length,
      x19 := rb.x8, x21 := (rb.sp - 224#64) + 48#64,
      x22 := (rb.sp - 224#64) + 40#64, x23 := (rb.sp - 224#64) + 32#64,
      x24 := speTagBaseWord + 9#64, x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx1 hx2 hx22 hx23 hx21_r hx24_r hsp_r hx29_r hx19_r
    subst hx1 hx2 hx22 hx23 hx21_r hx24_r hsp_r hx29_r hx19_r; rfl]
  rw [hsplit, hu48_split]
  sym_steps
  have hpure_dvs : (rb.sp - 224#64 + 144#64) - 48#64 = rb.sp - 224#64 + 96#64 ∧
      curPtr = curPtr ∧ BitVec.ofNat 64 curBs.length = BitVec.ofNat 64 curBs.length ∧
      (∃ hne : curBs ≠ [], 11 ≤ curBs.length ∨ (curBs.getLast hne).getLsbD 7 = false) ∧
      curBs.length < 2 ^ 64 ∧ (rb.sp - 224#64 + 96#64).toNat + 24 ≤ 2 ^ 64 ∧
      curPtr.toNat + curBs.length ≤ 2 ^ 64 ∧
      mallocPhysCost 72 ≤ paCur ∧ mallocSlotsCost 72 ≤ saCur :=
    ⟨hoff96, rfl, rfl, hcond, by unfold FILE_CAP at hbs_cap; omega,
      hsret24_bd, hcur_bd,
      (idkp_loop_cost72_err hc72 hpa hsa).1,
      (idkp_loop_cost72_err hc72 hpa hsa).2.1⟩
  sym_call (hprost.decode_varint_slice_ok (rb.sp - 224#64 + 96#64) curPtr dqSlice curBs paCur saCur)
  have hcs_c : CalleeSavedPreserved _ _ := ‹_›
  have hs_c := idkpSavedRegsLoop_after_call hs hcs_c
  cases hdec : decodeVarint curBs with
  | some p =>
    obtain ⟨key, rest⟩ := p
    dsimp only
    obtain ⟨k, hk1, hkle, hdrop_k⟩ := decodeVarintAux_suffix curBs 0 0 key rest hdec
    have hrest_le_cur : rest.length ≤ curBs.length := by rw [hdrop_k, List.length_drop]; omega
    obtain ⟨hrest_le, hd_rest⟩ :=
      drop_chain hcur_le hd_cur hrest_le_cur (suffix_of_drop_k hkle hdrop_k).2
    sym_open_inv [ProstBufCursorOwn] as ⟨hc168, hc32, _⟩
    rw [show (rb.sp - 224#64 + 32#64) + 8#64 = rb.sp - 224#64 + 40#64 by bv_omega]
    dsimp only [ptsToU64]
    sym_steps; sym_branch hblo
    · exfalso
      have hlt_bv : BitVec.ofNat 64 curBs.length <
          BitVec.ofNat 64 (curBs.length - rest.length) := by simpa using hblo
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold FILE_CAP at hbs_cap; omega),
        Nat.mod_eq_of_lt (by unfold FILE_CAP at hbs_cap; omega)] at hlt_bv
      omega
    · sym_step; sym_step; sym_step; sym_step; sym_step
      refine idkp_reaches_forget (rb.sp - 224#64 + 96#64) (leBytes64 0#64) 8 rfl
        (by sep_frame; exact Entails.rfl) ?_
      refine idkp_reaches_forget (rb.sp - 224#64 + 104#64) (leBytes64 key) 8 rfl
        (by sep_frame; exact Entails.rfl) ?_
      refine idkp_reaches_forget (rb.sp - 224#64 + 112#64)
        (leBytes64 (BitVec.ofNat 64 (curBs.length - rest.length))) 8 rfl
        (by sep_frame; exact Entails.rfl) ?_
      have hm48_sret : ptsToUninit (rb.sp - 224#64 + 96#64) 48 =
          (ptsToUninit (rb.sp - 224#64 + 96#64) 8 ∗
           ptsToUninit (rb.sp - 224#64 + 104#64) 8 ∗
           ptsToUninit (rb.sp - 224#64 + 112#64) 8 ∗
           ptsToUninit (rb.sp - 224#64 + 120#64) 24) := by
        rw [idkp_uninit_split (rb.sp - 224#64) 96 8 144 (by omega) (by omega),
            idkp_uninit_split (rb.sp - 224#64) 104 8 144 (by omega) (by omega),
            idkp_uninit_split (rb.sp - 224#64) 112 8 144 (by omega) (by omega)]
      have hptr_add : bs.length - curBs.length + (curBs.length - rest.length) =
          bs.length - rest.length := by omega
      have hlen_sub : BitVec.ofNat 64 curBs.length - BitVec.ofNat 64 (curBs.length - rest.length) =
          BitVec.ofNat 64 rest.length := by
        rw [bv64_ofNat_sub (by omega) (by unfold FILE_CAP at hbs_cap; omega)]
        congr 1; omega
      have hrest_bd : (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)).toNat + rest.length ≤ 2 ^ 64 := by
        have h := cursor_advance_bound hs_bd (by omega : bs.length - rest.length ≤ bs.length)
        rwa [show bs.length - (bs.length - rest.length) = rest.length by omega] at h
      have hcur_pack :
          (ptsTo (rb.sp - 224#64 + 168#64) .full (leBytes64 (rb.sp - 224#64 + 32#64)) ∗
           ptsTo (rb.sp - 224#64 + 32#64) .full
             (leBytes64 (slicePtr + BitVec.ofNat 64 (bs.length - curBs.length + (curBs.length - rest.length)))) ∗
           ptsTo (rb.sp - 224#64 + 40#64) .full
             (leBytes64 (BitVec.ofNat 64 curBs.length - BitVec.ofNat 64 (curBs.length - rest.length)))) ⊢
          ProstBufCursorOwn (rb.sp - 224#64 + 168#64) (rb.sp - 224#64 + 32#64)
            (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest := by
        rw [hptr_add, hlen_sub]
        unfold ProstBufCursorOwn
        rw [show (rb.sp - 224#64 + 32#64) + 8#64 = rb.sp - 224#64 + 40#64 by bv_omega]
        exact pure_sepConj_intro_left ⟨hc168, hc32, hrest_bd⟩ Entails.rfl
      apply reaches_perm_from_2nd
      · exact idkp_dispatch_at_dc m slicePtr key st dqSlice bs curBs rest
          paCur saCur physMin slotsMin stackCap rb hsp hsp_cap hstack_sub hsret_bd hs_bd hbs_cap
          hcur_pos hcur_le hd_cur hdec hinv hpa hsa
          hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire hprost
          (idkpSavedRegsLoop_step hs_c) rfl hih
      · dsimp only [IdkpSavedArea, IdkpFieldsStackOwn]; rw [hm48_sret, hsplit]
        sep_rw [hcur_pack]; sep_frame
  | none =>
    dsimp only
    sym_open_inv as ⟨boxPtr, pad8, hpad8⟩
    sym_open_inv [ProstBufCursorOwn] as ⟨_, _, _⟩
    rw [show (rb.sp - 224#64 + 32#64) + 8#64 = rb.sp - 224#64 + 40#64 by bv_omega]
    dsimp only [ptsToU64]
    refine Reaches.mono_pre
      (by sep_rw [prostDecodeErr0Own_to_box4 m.Block boxPtr]; exact Entails.rfl) ?_
    sym_steps to 0x25c
    have hne : curBs ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hdk : decodeKey curBs = none := by simp [decodeKey, hdec]
    have hnone : IdentityKeyPairStructure.decode bs = none := by
      rw [hinv, decodeLoop_step_key_none IdentityKeyPairStructure.mergeField hne hdk]
    rw [idkp_err_of_decode_none hnone]
    refine idkp_reaches_forget (rb.sp - 224#64 + 168#64) (leBytes64 (rb.sp - 224#64 + 32#64)) 8 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 32#64) (leBytes64 curPtr) 8 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 40#64) (leBytes64 (BitVec.ofNat 64 curBs.length)) 8 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 96#64) (leBytes64 1#64) 8 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 104#64) (leBytes64 boxPtr) 8 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 112#64) pad8 8 hpad8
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
    have hm48_sret : ptsToUninit (rb.sp - 224#64 + 96#64) 48 =
        (ptsToUninit (rb.sp - 224#64 + 96#64) 8 ∗
         ptsToUninit (rb.sp - 224#64 + 104#64) 8 ∗
         ptsToUninit (rb.sp - 224#64 + 112#64) 8 ∗
         ptsToUninit (rb.sp - 224#64 + 120#64) 24) := by
      rw [idkp_uninit_split (rb.sp - 224#64) 96 8 144 (by omega) (by omega),
          idkp_uninit_split (rb.sp - 224#64) 104 8 144 (by omega) (by omega),
          idkp_uninit_split (rb.sp - 224#64) 112 8 144 (by omega) (by omega)]
    apply reaches_perm_from_2nd
    · exact idkp_err_at_25c m slicePtr dqSlice bs physMin slotsMin stackCap rb
        boxPtr st (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
        hsp hsp_cap hstack_sub hsret_bd
        (idkp_loop_cost72_err hc72 hpa hsa).2.2.2.2.2.2.1
        (idkp_loop_cost72_err hc72 hpa hsa).2.2.2.2.2.2.2
        hpl halloc hcore hrt hm (idkpSavedRegsX24_step hs_c.2) rfl
    · dsimp only [IdkpSavedArea, IdkpFieldsStackOwn]; rw [hm48, hm48_sret, hsplit]; sep_frame

/-! ## 3. `decode_varint_slow` Path (`+0x130..+0x140`) -/

theorem idkp_key_slow_at_130 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (slicePtr : BitVec 64)
    (st : IdentityKeyPairStructure) (dqSlice : Dfrac) (bs curBs : List (BitVec 8))
    (paCur saCur physMin slotsMin stackCap : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp_cap : stackCap ≤ rb.sp.toNat) (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap)
    (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64) (hs_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hbs_cap : bs.length ≤ FILE_CAP)
    (hcur_pos : 1 ≤ curBs.length) (hcur_le : curBs.length ≤ bs.length)
    (hd_cur : curBs = bs.drop (bs.length - curBs.length))
    (hinv : IdentityKeyPairStructure.decode bs =
      decodeFieldsLoop IdentityKeyPairStructure.mergeField curBs.length st curBs)
    (hpa : physMin + prostLoopPhys curBs.length ≤ paCur)
    (hsa : slotsMin + prostLoopSlots curBs.length ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : DecodeVarintSlowOk onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m)
    (hs : IdkpSavedRegsLoop rb r)
    (hih : IdkpLoopIH ctx m slicePtr dqSlice bs physMin slotsMin stackCap rb curBs.length) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x130#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 32 ∗
        ProstBufCursorOwn (rb.sp - 224#64 + 168#64) (rb.sp - 224#64 + 32#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)) curBs ∗
        IdkpFieldsStackOwn m.Block (rb.sp - 224#64) st ∗
        ptsToUninit (rb.sp - 224#64 + 96#64) 48 ∗
        ptsToUninit rb.x8 72 ∗
        ptsTo slicePtr dqSlice bs ∗
        m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (tryFromIdentityKeyPair bs)
        physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hv134 := hpl.no_veneers identityKeyPairTryFromAtom.id 0x134
  have hsp224_al := idkp_sub224_align16 rb (stackCap - 224) hsp (by omega)
  have hsp224_bd := idkp_sub224_bound rb (stackCap - 224) (by omega)
  have hsl_st : 96 + m.mallocStackNeed ≤ stackCap - 224 := by
    have hb := (prostDecodeSubStack_bounds m).2.2.2.2.1; omega
  have hoff168 := (idkp_off_eq (rb.sp - 224#64)).2.2.2.1
  have hc72 := prostCost72_bounds
  have hsplit := ptsTo_split_at_drop (dq := dqSlice) hs_bd hcur_le hd_cur
  let curPtr := slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)
  dsimp only [IdkpSavedArea, IdkpFieldsStackOwn]
  have hx21_r := hs.1; have hx24_r := hs.2.1; have hsp_r := hs.2.2.1
  have hx29_r := hs.2.2.2.1; have hx19_r := hs.2.2.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x8, x21 := (rb.sp - 224#64) + 48#64,
      x24 := speTagBaseWord + 9#64, x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx21_r hx24_r hsp_r hx29_r hx19_r
    subst hx21_r hx24_r hsp_r hx29_r hx19_r; rfl]
  sym_open_inv [ProstBufCursorOwn] as ⟨hc168, hc32, hcData⟩
  rw [hsplit]
  sym_steps
  have hpa72 : mallocPhysCost 72 ≤ paCur := (idkp_loop_cost72_err hc72 hpa hsa).1
  have hsa72 : mallocSlotsCost 72 ≤ saCur := (idkp_loop_cost72_err hc72 hpa hsa).2.1
  have hpure_sl : (rb.sp - 224#64 + 144#64) + 24#64 = rb.sp - 224#64 + 168#64 ∧
      curBs.length < 2 ^ 64 ∧ curPtr.toNat + curBs.length ≤ 2 ^ 64 :=
    ⟨hoff168, by unfold FILE_CAP at hbs_cap; omega, hcData⟩
  have herr_pre : m.Heap paCur saCur ⊢
      ⌜mallocPhysCost 72 ≤ paCur ∧ mallocSlotsCost 72 ≤ saCur⌝ ∗ m.Heap paCur saCur :=
    pure_sepConj_intro_left ⟨hpa72, hsa72⟩ Entails.rfl
  have hslice_pack :
      (ptsToU64 (rb.sp - 224#64 + 32#64) .full curPtr ∗
       ptsToU64 (rb.sp - 224#64 + 32#64 + 8#64) .full (BitVec.ofNat 64 curBs.length)) ⊢
      SliceRefOwn (rb.sp - 224#64 + 32#64) curPtr curBs.length := Entails.rfl
  refine Reaches.mono_pre (by sep_rw [hslice_pack]; sep_rw [herr_pre]; exact Entails.rfl) ?_
  sym_call (hslow (rb.sp - 224#64 + 168#64) (rb.sp - 224#64 + 32#64)
    curPtr .full dqSlice curBs paCur saCur)
  have hcs_c : CalleeSavedPreserved _ _ := ‹_›
  have hs_c := idkpSavedRegsLoop_after_call hs hcs_c
  dsimp only [DecodeVarintSlowPost, SliceRefOwn]
  cases hvs : varintSlow curBs with
  | some p =>
    obtain ⟨key, k⟩ := p
    dsimp only
    sym_open_inv as ⟨hx0_0, hx1_key, _, _⟩
    obtain ⟨hk1, hkle, hdec⟩ := (varintSlow_some_iff curBs key k).mp hvs
    let rest := curBs.drop k
    have hrest_len : rest.length = curBs.length - k := List.length_drop
    have hrest_le_cur : rest.length ≤ curBs.length := by rw [hrest_len]; omega
    have hk_eq : k = curBs.length - rest.length := by rw [hrest_len]; omega
    obtain ⟨hrest_le, hd_rest⟩ :=
      drop_chain hcur_le hd_cur hrest_le_cur (suffix_of_drop_k hkle rfl).2
    have hptr_eq : curPtr + BitVec.ofNat 64 k =
        slicePtr + BitVec.ofNat 64 (bs.length - rest.length) := by
      dsimp only [curPtr]
      rw [hk_eq]
      exact cursor_chain_ptr slicePtr (nextLen := rest.length)
        (by unfold FILE_CAP at hbs_cap; omega) hcur_le hrest_le_cur
    have hrest_bd : (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)).toNat + rest.length ≤ 2 ^ 64 := by
      have h := cursor_advance_bound hs_bd (by omega : bs.length - rest.length ≤ bs.length)
      rwa [show bs.length - (bs.length - rest.length) = rest.length by omega] at h
    rw [hx0_0, hx1_key]
    sym_steps to 0x0dc
    have hcur_pack :
        (ptsToU64 (rb.sp - 224#64 + 168#64) .full (rb.sp - 224#64 + 32#64) ∗
         ptsToU64 (rb.sp - 224#64 + 32#64) .full (curPtr + BitVec.ofNat 64 k) ∗
         ptsToU64 (rb.sp - 224#64 + 32#64 + 8#64) .full (BitVec.ofNat 64 (curBs.length - k))) ⊢
        ProstBufCursorOwn (rb.sp - 224#64 + 168#64) (rb.sp - 224#64 + 32#64)
          (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest := by
      rw [hptr_eq, ← hrest_len]
      exact pure_sepConj_intro_left ⟨hc168, hc32, hrest_bd⟩ Entails.rfl
    apply reaches_perm_from_2nd
    · exact idkp_dispatch_at_dc m slicePtr key st dqSlice bs curBs rest
        paCur saCur physMin slotsMin stackCap rb hsp hsp_cap hstack_sub hsret_bd hs_bd hbs_cap
        hcur_pos hcur_le hd_cur hdec hinv hpa hsa
        hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire hprost
        (idkpSavedRegsLoop_step hs_c) rfl hih
    · dsimp only [IdkpSavedArea, IdkpFieldsStackOwn]; rw [hsplit]
      sep_rw [hcur_pack]; sep_frame
  | none =>
    dsimp only
    sym_open_inv as ⟨padBs, hx0_1, hpad40⟩
    have hdec_none := decodeVarint_none_of_varintSlow_none hvs
    have hne : curBs ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hdk : decodeKey curBs = none := by simp [decodeKey, hdec_none]
    have hnone : IdentityKeyPairStructure.decode bs = none := by
      rw [hinv, decodeLoop_step_key_none IdentityKeyPairStructure.mergeField hne hdk]
    have hkind_no := prostKindNonOwning_of_word padBs hpad40 (k := 1) (by decide) rfl
    have hbox := prostDecodeErrInner_to_box4 m.Block (callRetRegs hcs_c).x1
      (c := 0) [] hkind_no (by decide)
    refine Reaches.mono_pre (by sep_rw [hbox]; exact Entails.rfl) ?_
    rw [hx0_1, show (rb.sp - 224#64 + 32#64) + 8#64 = rb.sp - 224#64 + 40#64 by bv_omega,
        idkp_err_of_decode_none hnone]
    dsimp only [ptsToU64]
    sym_steps to 0x25c
    refine idkp_reaches_forget (rb.sp - 224#64 + 168#64) (leBytes64 (rb.sp - 224#64 + 32#64)) 8 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 32#64)
      (leBytes64 (curPtr + BitVec.ofNat 64 (min 10 curBs.length))) 8 rfl
      (by sep_frame; exact Entails.rfl) ?_
    refine idkp_reaches_forget (rb.sp - 224#64 + 40#64)
      (leBytes64 (BitVec.ofNat 64 (curBs.length - min 10 curBs.length))) 8 rfl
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
    · exact idkp_err_at_25c m slicePtr dqSlice bs physMin slotsMin stackCap rb
        _ st (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
        hsp hsp_cap hstack_sub hsret_bd
        (idkp_loop_cost72_err hc72 hpa hsa).2.2.2.2.2.2.1
        (idkp_loop_cost72_err hc72 hpa hsa).2.2.2.2.2.2.2
        hpl halloc hcore hrt hm (idkpSavedRegsX24_step hs_c.2) rfl
    · dsimp only [IdkpSavedArea, IdkpFieldsStackOwn]; rw [hm48, hsplit]; sep_frame

end LibsignalBinary.Proofs.Protocol.CoreVerify4b
