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
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base
import LibsignalBinary.Proofs.Spqr.RawVecBase
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoVarintEncBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintBytes
import LibsignalBinary.Proofs.Spqr.ProtoVarintDecBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintDec
import LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergePos

/-!
# SPQR v1.6.0 `prost::encoding::bytes::merge` Contract (`ProtoVarintBytesMerge`)

Assembles the top-level `AbiCallOk` contract `prost_bytes_merge_atom_ok` (`prostBytesMergeSpec`) for
`rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs9vWyNfiRYgx_4spqrAtom`
by dispatching from `+0x00..+0xac` into the error epilogues (`bytes_merge_err_from_at_74`),
zero-length path (`bytes_merge_ok_zero_at_e0`), and positive-length path
(`bytes_merge_ok_pos_at_ac`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMerge

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit StackBelow regsOwn Reaches
  sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_elim sepExists_mono
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rustAllocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec
  rawVecMinNonZeroCap rawVecGrowCapGen rawVecGrowCapGen_ge_req rawVecGrowCapGen_pos
  rawVecGrowCapGen_le_of_bounds doReserveFreshSpec doReserveGrowSpec
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType decodeVarint mergeBytes
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (unifiedRdlAllocSpec)
open LibsignalBinary.Proofs.Wire.Prost (prostDecodeErrorFromSpec)
open LibsignalBinary.Proofs.Spqr.Defs (
  extProstDecodeErrorFromSym SpqrByteVecOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (
  ProstBufCursorOwn ProstKindNonOwning ProstDecodeErrOwn
  prostDecodeVarintSpec prostBytesMergeSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  decodeVarintAtom bytesMergeAtom bytesMergeOffs veneersNone ProtoEncodePlacement ProtoVarintCodeCtx
  veneer_none_of_all prostDecodeErrOwn_of_inner_zero uninit_split_at ptsTo_append_at
  reserveStepPhys mallocPhysCost_le_reserveStepPhys mallocSlotsCost_le_32
  reallocPhysCost_le_reserveStepPhys reallocSlotsCost_le_36
  SpqrBytesFromVecDeps
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (spqrDoReserveAtom reaches_pure_4th)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Spqr.ProtoVarintEncBase (spqrVecU8ReserveSpec spqr_vec_u8_reserve_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBytes (reaches_stack_bound)
open LibsignalBinary.Proofs.Spqr.ProtoVarintDecBase (
  prostKindNonOwning_of_word ptsToU64_pair_eq decodeVarintAux_ok_drop
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintDec (prost_decode_varint_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase (
  ctx_code_bytes_merge mergeBytes_of_wt_ne mergeBytes_of_decode_err
  mergeBytes_of_underflow mergeBytes_of_ok wmask_ff_eq_two_iff
  sp_sub224_bound BytesMergeSavedRegs bmSavedRegs_step bmSavedRegs_after_call
  BytesMergeSavedArea reaches_forget_ptsTo_any reaches_materialize_any
  BytesFromVecCodeDeps BytesFromVecCodeDepsU bytes_merge_ok_zero_at_e0_of_code
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergePos (
  bytes_merge_ok_pos_at_ac_of_code reserve_empty_tail_eq
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  MaybeZeroCapByteVecOwn maybeZeroCapByteVec_to_spqrByteVecOwn
  SpqrBytesFromVecDepsU spqrVecU8ReserveUnifiedSpec prostBytesMergeUnifiedSpec
)

private theorem len_bit63_false {len : BitVec 64} (hlt : len.toNat < 2 ^ 63) :
    len.getLsbD 63 = false := by
  rw [BitVec.getLsbD_eq_getElem (by decide : 63 < 64), BitVec.getElem_eq_testBit_toNat,
    Nat.testBit_lt_two_pow hlt]

private theorem drop_offset_of_decodeVarint_ok {bs rest : List (BitVec 8)} {len : BitVec 64}
    (hok : decodeVarint bs = .ok (len, rest)) :
    bs.length - rest.length ≤ bs.length ∧ rest = bs.drop (bs.length - rest.length) := by
  dsimp only [decodeVarint] at hok
  obtain ⟨k, _, hk_le, hrest_eq⟩ := decodeVarintAux_ok_drop 10 0 0#64 bs hok
  have hr_len : rest.length = bs.length - k := by rw [hrest_eq, List.length_drop]
  have hk_eq : bs.length - rest.length = k := by omega
  rw [hk_eq]
  exact ⟨hk_le, hrest_eq⟩

private theorem reaches_cursor_data_bound {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {bufPtrPtr slicePtr dataPtr : BitVec 64} {bs : List (BitVec 8)}
    {P F : SepProp} {post : BitVec 64 → SepProp}
    (hextract : P ⊢ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ F)
    (hk : dataPtr.toNat + bs.length ≤ 2 ^ 64 →
      Reaches onExit pc (ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ F) post) :
    Reaches onExit pc P post := by
  have hdup : ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ⊢
      ⌜dataPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs := by
    unfold ProstBufCursorOwn
    exact pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ =>
      pure_sepConj_intro_left h3 (pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl)
  exact Reaches.mono_pre
    (Entails.trans hextract (Entails.trans (sepConj_mono_left F hdup) (by sep_perm)))
    (Reaches.pure_left hk)

private theorem reaches_swap_first_into_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A ctx : SepProp} {r : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ (A ∗ Rest)) post) :
    Reaches onExit pc (A ∗ (ctx ∗ (regsOwn r ∗ Rest))) post :=
  Reaches.mono_pre (by sep_perm) h

private theorem bytes_merge_err_from_at_78 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {rCur : MachineRegs}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vecPtr bufPtrPtr slicePtr dataPtr curDataPtr curLenWord : BitVec 64)
    (dq : Dfrac) (oldBs bs kindBytes : List (BitVec 8))
    (pa sa physAvail slotsAvail physNeed slotsNeed subStack allocStackNeed : Nat)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hsp224 : 224 + subStack ≤ rb.sp.toNat)
    (hsub_stack : 32 + allocStackNeed ≤ subStack)
    (hcode : ctx ⊢ CodeAtomLoaded bytesMergeAtom pl)
    (hv78 : pl.veneerAt bytesMergeAtom.id 0x78 = none)
    (herr_from : ∀ (kindPtr : BitVec 64) (kb : List (BitVec 8)) (pa0 sa0 : Nat),
      AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
        (prostDecodeErrorFromSpec heap block kindPtr .full kb pa0 sa0 allocStackNeed))
    (hkind_len : kindBytes.length = 48)
    (hkind_ok : ProstKindNonOwning kindBytes)
    (hpa_pre : mallocPhysCost 72 ≤ pa) (hsa_pre : mallocSlotsCost 72 ≤ sa)
    (hpa_rem : physAvail - physNeed ≤ pa - mallocPhysCost 72)
    (hsa_rem : slotsAvail - slotsNeed ≤ sa - mallocSlotsCost 72)
    (hs : BytesMergeSavedRegs rb rCur)
    (hx0 : rCur.x0 = rb.sp - 224#64 + 8#64) :
    Reaches onExit (pl.atomAddr bytesMergeAtom.id + 0x78#64)
      (ctx ∗ regsOwn rCur ∗ BytesMergeSavedArea rb subStack ∗
        ptsToUninit (rb.sp - 224#64) 8 ∗
        ptsTo (rb.sp - 224#64 + 8#64) .full kindBytes ∗
        ptsToUninit (rb.sp - 224#64 + 56#64) 104 ∗
        SpqrByteVecOwn block vecPtr .full oldBs ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToU64 slicePtr .full curDataPtr ∗
        ptsToU64 (slicePtr + 8#64) .full curLenWord ∗
        ptsTo dataPtr dq bs ∗
        heap pa sa)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (224 + subStack) ∗
          (∃ₛ physAfter slotsAfter : Nat,
            ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
            SpqrByteVecOwn block vecPtr .full oldBs ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗
            ptsToUninit slicePtr 16 ∗
            ptsTo dataPtr dq bs ∗
            ProstDecodeErrOwn block rb'.x0 0 ∗
            heap physAfter slotsAfter)) := by
  dsimp only [BytesMergeSavedArea]
  have hsp_bd := sp_sub224_bound hsp224
  have h224_le : 224 ≤ rb.sp.toNat := by omega
  have hsp_r := hs.1; have hx29_r := hs.2.1
  conv => arg 3; arg 2; arg 1; rw [show rCur = { rCur with
      x0 := rb.sp - 224#64 + 8#64, x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } by
    cases rCur; dsimp at hx0 hsp_r hx29_r; subst hx0 hsp_r hx29_r; rfl]
  have hcall := herr_from (rb.sp - 224#64 + 8#64) kindBytes pa sa
  have hpure :
      rb.sp - 224#64 + 8#64 = rb.sp - 224#64 + 8#64 ∧
      (rb.sp - 224#64 + 8#64).toNat + 48 ≤ 2 ^ 64 ∧
      kindBytes.length = 48 ∧ mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa := by
    have hadd8 : (rb.sp - 224#64 + 8#64).toNat = (rb.sp - 224#64).toNat + 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 8 < 2 ^ 64)]
    exact ⟨rfl, by omega, hkind_len, hpa_pre, hsa_pre⟩
  sym_call hcall
  have hcs_call : CalleeSavedPreserved _ _ := ‹_›
  have hs_call := bmSavedRegs_after_call hs hcs_call
  have hsl_eq := (ptsToU64_pair_eq slicePtr curDataPtr curLenWord).symm
  sep_rw [Entails.of_eq hsl_eq]
  refine reaches_forget_ptsTo_any slicePtr (leBytes64 curDataPtr ++ leBytes64 curLenWord) 16
    (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
  sym_steps
  have hcs_fields := hs_call.2.2; cases hcs_fields
  sym_stack_free
  sym_ret
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost 72))
  refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 72))
  refine pure_sepConj_intro_left ⟨hpa_rem, hsa_rem⟩ ?_
  sep_cancel
  exact Entails.trans (AtomSep.sepConj_elim_right _ _)
    (prostDecodeErrOwn_of_inner_zero block _ kindBytes hkind_ok)

/-- Unified `AbiCallOk` contract for `prost::encoding::bytes::merge<Vec<u8>, &[u8]>`, shared
between worst-case `MallocngIface` (`fresh = false, canErr = True`) and pooled `DeserHeap0`
(`fresh = true, canErr = False`). -/
theorem prost_bytes_merge_unified_of_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots freeRefund : Nat → Nat)
    (fresh : Bool) (canErr : Prop)
    (vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64)
    (fromStackNeed dropStackNeed decStackNeed allocStackNeed resStackNeed subStack : Nat)
    (deps : BytesFromVecCodeDepsU onExit pl ctx heap block freeRefund
      vtEmpty fnDropEmpty vtEven fnDropEven fromStackNeed dropStackNeed)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (physAvail slotsAvail decPhys decSlots resPhys resSlots physNeed slotsNeed : Nat)
    (hsub_dec : decStackNeed ≤ subStack) (hsub_from : fromStackNeed ≤ subStack)
    (hsub_drop : dropStackNeed ≤ subStack) (hsub_alloc : allocStackNeed ≤ subStack)
    (hsub_res : resStackNeed ≤ subStack) (hsub_err : canErr → 32 + allocStackNeed ≤ subStack)
    (hnoerr : ¬ canErr → wt = .lengthDelimited ∧
      ∃ len rest, decodeVarint bs = .ok (len, rest) ∧ len.toNat ≤ rest.length)
    (hdec_budget : decPhys ≤ physNeed ∧ decSlots ≤ slotsNeed)
    (herr_budget : canErr → mallocPhysCost 72 ≤ physNeed ∧ mallocSlotsCost 72 ≤ slotsNeed)
    (hpos_budget : ∀ len rest, decodeVarint bs = .ok (len, rest) → len ≠ 0#64 →
      len.toNat ≤ rest.length →
      len.toNat ≤ maxReq ∧ allocPhys len.toNat + resPhys ≤ physNeed ∧
        allocSlots len.toNat + resSlots ≤ slotsNeed)
    (hcode : ctx ⊢ CodeAtomLoaded bytesMergeAtom pl)
    (hven : veneersNone pl bytesMergeAtom.id bytesMergeOffs = true)
    (hdec_call : AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
      (prostDecodeVarintSpec heap block bufPtrPtr slicePtr dataPtr dq bs
        physAvail slotsAvail decPhys decSlots decStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed))
    (hreserve : ∀ len rest, decodeVarint bs = .ok (len, rest) → len ≠ 0#64 →
      len.toNat ≤ rest.length → ∀ (oldPtr : BitVec 64) (oldCap : Nat),
      (fresh = true → oldCap = 0) → oldCap < len.toNat →
      AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
        (spqrVecU8ReserveUnifiedSpec heap block vecPtr oldPtr oldCap len.toNat
          (physAvail - allocPhys len.toNat) (slotsAvail - allocSlots len.toNat)
          resPhys resSlots resStackNeed))
    (hmemcpy : ∀ (dqSrc : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs))
    (herr_from : canErr → ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa0 sa0 : Nat),
      AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
        (prostDecodeErrorFromSpec heap block kindPtr .full kindBytes pa0 sa0 allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr bytesMergeAtom.id) ctx
      (prostBytesMergeUnifiedSpec fresh heap block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
        physAvail slotsAvail physNeed slotsNeed (224 + subStack)) := by
  have hv30 := veneer_none_of_all hven (off := 0x30)
  have hv78 := veneer_none_of_all hven (off := 0x78)
  have hv1f0 := veneer_none_of_all hven (off := 0x1f0)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [prostBytesMergeUnifiedSpec]
  refine reaches_pure_4th fun ⟨hx0_wt, hx1, hx2, hbs62, hpa_in, hsa_in⟩ => ?_
  subst hx1 hx2
  refine reaches_stack_bound (by sep_frame; exact Entails.rfl) fun hsp224 => ?_
  refine reaches_cursor_data_bound (by sep_frame; exact Entails.rfl) fun hdata_bd => ?_
  sym_stack_alloc 224
  have hsp0_bd : (rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := sp_sub224_bound hsp224
  have hsub_eq : 224 + subStack - 224 = subStack := by omega
  have hu0 : ptsToUninit (rb.sp - 224#64) 224 =
      ptsToUninit ((rb.sp - 224#64) + 0#64) (224 - 0) := by rw [BitVec.add_zero]
  rw [hsub_eq, hu0,
    uninit_split_at (rb.sp - 224#64) 0 160 224 (by omega) hsp0_bd,
    uninit_split_at (rb.sp - 224#64) 160 16 224 (by omega) hsp0_bd,
    uninit_split_at (rb.sp - 224#64) 176 16 224 (by omega) hsp0_bd,
    uninit_split_at (rb.sp - 224#64) 192 16 224 (by omega) hsp0_bd]
  have hadd0 : (rb.sp - 224#64) + 0#64 = rb.sp - 224#64 := BitVec.add_zero _
  rw [hadd0, show BitVec.ofNat 64 (192 + 16) = 208#64 from rfl]
  have hx0_wt32 : (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x0)).truncate 8 =
      wt.toU32.truncate 8 := by simpa using hx0_wt
  have hs0 : BytesMergeSavedRegs rb
      { rb with x29 := (rb.sp - 224#64) + 160#64, sp := rb.sp - 224#64 } :=
    ⟨rfl, rfl, CalleeSavedPreserved.refl _⟩
  sym_steps; sym_branch hbne_wt
  · -- `wt ≠ .lengthDelimited` -> `+0x5c..+0x74` `UnexpectedWireType`
    have hwt_ne : wt ≠ .lengthDelimited := by
      intro heq
      have h2 := (wmask_ff_eq_two_iff hx0_wt32).mpr heq
      simp only [bne_iff_ne, ne_eq] at hbne_wt
      exact hbne_wt h2
    have hcan : canErr := Classical.byContradiction fun hnc => hwt_ne (hnoerr hnc).1
    have ⟨hm72_phys, hm72_slots⟩ := herr_budget hcan
    have hsub_e := hsub_err hcan
    rw [mergeBytes_of_wt_ne bs hwt_ne]
    dsimp only []
    sep_rw [maybeZeroCapByteVec_to_spqrByteVecOwn fresh block rb.x1 oldBs]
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
    sym_steps
    refine reaches_materialize_any (rb.sp - 224#64 + 18#64) 38
      (by sep_frame; exact Entails.rfl) fun pad38 hpad38 => ?_
    have hsp17_bd : (rb.sp - 224#64 + 17#64).toNat + (1 + 38) ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 17 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 17 < 2 ^ 64)]; omega
    have hsp16_bd : (rb.sp - 224#64 + 16#64).toNat + (1 + 39) ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 16 < 2 ^ 64)]; omega
    have hsp8_bd : (rb.sp - 224#64 + 8#64).toNat + (8 + 40) ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 8 < 2 ^ 64)]; omega
    have hl8_6 : (leBytes64 0x8000000000000006#64).length = 8 := by simp [leBytes64]
    have hcomb1 := ptsTo_append_at (rb.sp - 224#64 + 17#64)
      [BitVec.truncate 8 2#64] pad38 (by rw [List.length_singleton, hpad38]; exact hsp17_bd)
    have h17_1 : (rb.sp - 224#64 + 17#64) + BitVec.ofNat 64 [BitVec.truncate 8 2#64].length =
        rb.sp - 224#64 + 18#64 := by change (rb.sp - 224#64 + 17#64) + 1#64 = _; rw [BitVec.add_assoc]; rfl
    rw [h17_1] at hcomb1
    have hcomb2 := ptsTo_append_at (rb.sp - 224#64 + 16#64)
      [BitVec.truncate 8 rb.x0] ([BitVec.truncate 8 2#64] ++ pad38)
      (by rw [List.length_singleton, List.length_append, List.length_singleton, hpad38]; exact hsp16_bd)
    have h16_1 : (rb.sp - 224#64 + 16#64) + BitVec.ofNat 64 [BitVec.truncate 8 rb.x0].length =
        rb.sp - 224#64 + 17#64 := by change (rb.sp - 224#64 + 16#64) + 1#64 = _; rw [BitVec.add_assoc]; rfl
    rw [h16_1] at hcomb2
    have hcomb3 := ptsTo_append_at (rb.sp - 224#64 + 8#64)
      (leBytes64 0x8000000000000006#64)
      ([BitVec.truncate 8 rb.x0] ++ ([BitVec.truncate 8 2#64] ++ pad38))
      (by rw [hl8_6, List.length_append, List.length_singleton, List.length_append, List.length_singleton, hpad38]; exact hsp8_bd)
    have h8_8 : (rb.sp - 224#64 + 8#64) + BitVec.ofNat 64 (leBytes64 0x8000000000000006#64).length =
        rb.sp - 224#64 + 16#64 := by
      rw [hl8_6, BitVec.add_assoc]; rfl
    rw [h8_8] at hcomb3
    apply reaches_swap_first_into_frame
    apply reaches_perm_from_2nd
    · refine bytes_merge_err_from_at_78 heap block rb.x1 rb.x2 slicePtr dataPtr
        dataPtr (BitVec.ofNat 64 bs.length) dq oldBs bs
        (leBytes64 0x8000000000000006#64 ++
          ([BitVec.truncate 8 rb.x0] ++ ([BitVec.truncate 8 2#64] ++ pad38)))
        physAvail slotsAvail physAvail slotsAvail physNeed slotsNeed subStack allocStackNeed
        rb hsp hsp224 hsub_e hcode hv78 (herr_from hcan)
        (by simp [leBytes64, hpad38])
        (prostKindNonOwning_of_word _ (k := 6) (by decide) rfl)
        (by omega) (by omega) (by omega) (by omega) ?_ ?_
      · exact bmSavedRegs_step hs0
      · rfl
    · dsimp only [BytesMergeSavedArea]
      refine Entails.trans (show _ ⊢
        (ptsTo (rb.sp - 224#64 + 8#64) .full (leBytes64 0x8000000000000006#64) ∗
          (ptsTo (rb.sp - 224#64 + 16#64) .full [BitVec.truncate 8 rb.x0] ∗
            (ptsTo (rb.sp - 224#64 + 17#64) .full [BitVec.truncate 8 2#64] ∗
              ptsTo (rb.sp - 224#64 + 18#64) .full pad38))) ∗ _ by sep_frame; exact Entails.rfl) ?_
      rw [hcomb1, hcomb2, hcomb3]
      sep_perm
  · -- `wt = .lengthDelimited`: call `decode_varint` at `+0x30`
    have hwt_eq : wt = .lengthDelimited := by
      simp only [bne_eq_false_iff_eq] at hbne_wt
      exact (wmask_ff_eq_two_iff hx0_wt32).mp hbne_wt
    subst hwt_eq
    sym_steps
    have hpure_dec :
        rb.x2 = rb.x2 ∧ decPhys ≤ physAvail ∧ decSlots ≤ slotsAvail :=
      ⟨rfl, by omega, by omega⟩
    sym_call hdec_call
    have hcs_dec : CalleeSavedPreserved _ _ := ‹_›
    have hs_dec := bmSavedRegs_after_call hs0 hcs_dec
    cases hdec_res : decodeVarint bs with
    | error e =>
      dsimp only []
      rw [mergeBytes_of_decode_err hdec_res]
      sep_rw [maybeZeroCapByteVec_to_spqrByteVecOwn fresh block rb.x1 oldBs]
      sym_open_inv as ⟨paErr, saErr, hx0_1, hpa_err, hsa_err⟩
      sym_steps; sym_branch htbnz_err
      · sym_steps
        have hcs_fields := hs_dec.2.2; cases hcs_fields
        sym_stack_free
        sym_ret
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        refine Entails.trans ?_ (sepExists_intro _ paErr)
        refine Entails.trans ?_ (sepExists_intro _ saErr)
        refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
        sep_perm
      · exfalso; rw [hx0_1] at htbnz_err; cases htbnz_err
    | ok valRest =>
      rcases valRest with ⟨len, rest⟩
      dsimp only []
      sym_open_inv as ⟨hx0_0, hx1_len⟩
      sym_steps
      rw [hx1_len]
      sym_branch htbnz_ok
      · exfalso; rw [hx0_0] at htbnz_ok; cases htbnz_ok
      · obtain ⟨hk_le, hrest_drop⟩ := drop_offset_of_decodeVarint_ok hdec_res
        have hr_le : rest.length ≤ bs.length := by rw [hrest_drop, List.length_drop]; omega
        sym_open_inv [ProstBufCursorOwn] as ⟨hbpp_bd, hsl_bd, hrest_bd⟩
        sym_steps; sym_branch hbhs_len
        · -- `len.toNat ≤ rest.length` -> `+0x94`
          have hlen_le : len.toNat ≤ rest.length := by
            have hge : len ≤ BitVec.ofNat 64 rest.length := by simpa using hbhs_len
            rw [BitVec.le_def, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64)] at hge
            exact hge
          rw [mergeBytes_of_ok hdec_res hlen_le]
          have hpack_cur :
              (ptsToU64 rb.x2 .full slicePtr ∗
                ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) ∗
                ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest.length)) ⊢
              ProstBufCursorOwn rb.x2 slicePtr
                (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) rest := by
            unfold ProstBufCursorOwn
            exact pure_sepConj_intro_left ⟨hbpp_bd, hsl_bd, hrest_bd⟩ Entails.rfl
          sym_branch htbz_63
          · by_cases hlen0 : len = 0#64
            · -- `len = 0` -> `+0xac: cbz x0, 0xe0` -> `bytes_merge_ok_zero_at_e0`
              have htk0 : rest.take len.toNat = [] := by simp [hlen0]
              have hdr0 : rest.drop len.toNat = rest := by simp [hlen0]
              rw [htk0, hdr0]
              sym_branch hcbz0
              · apply reaches_perm_from_2nd
                · refine bytes_merge_ok_zero_at_e0_of_code heap block freeRefund fresh
                    vtEmpty fnDropEmpty vtEven fnDropEven
                    fromStackNeed dropStackNeed deps rb.x1 rb.x2 slicePtr dataPtr
                    (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq oldBs bs rest
                    physAvail slotsAvail physNeed slotsNeed subStack rb
                    hsp hsp224 hsub_from hsub_drop (by omega) rfl hcode hv1f0
                    ?_ hlen0 ?_ ?_ ?_ ?_
                  · exact bmSavedRegs_step hs_dec
                  all_goals rfl
                · dsimp only [BytesMergeSavedArea]
                  exact Entails.trans (by sep_frame; exact Entails.rfl)
                    (Entails.trans (sepConj_mono_left _ hpack_cur) (by sep_perm))
              · exfalso
                simp only [beq_eq_false_iff_ne, ne_eq] at hcbz0
                exact hcbz0 hlen0
            · -- `len ≠ 0` -> `bytes_merge_ok_pos_at_ac_of_code`
              obtain ⟨hlen_max, hpos_p, hpos_s⟩ := hpos_budget len rest hdec_res hlen0 hlen_le
              apply reaches_perm_from_2nd
              · refine bytes_merge_ok_pos_at_ac_of_code heap block maxReq allocPhys allocSlots freeRefund fresh
                  vtEmpty fnDropEmpty vtEven fnDropEven
                  fromStackNeed dropStackNeed allocStackNeed resPhys resSlots resStackNeed deps
                  rb.x1 rb.x2 slicePtr dataPtr
                  (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) len dq oldBs bs rest
                  (bs.length - rest.length) physAvail slotsAvail physAvail slotsAvail
                  physNeed slotsNeed subStack rb
                  hsp hsp224 hsub_from hsub_drop hsub_alloc hsub_res hlen0 hlen_le
                  hk_le hrest_drop rfl hbs62 hdata_bd hlen_max
                  (by omega) (by omega) (by omega) (by omega)
                  hcode hven hshim halloc (hreserve len rest hdec_res hlen0 hlen_le) hmemcpy ?_
                  ?_ ?_ ?_
                · exact bmSavedRegs_step hs_dec
                all_goals rfl
              · dsimp only [BytesMergeSavedArea]
                exact Entails.trans (by sep_frame; exact Entails.rfl)
                  (Entails.trans (sepConj_mono_left _ hpack_cur) (by sep_perm))
          · exfalso
            have hb63 : len.getLsbD 63 = false := len_bit63_false (by omega)
            rw [hb63] at htbz_63
            cases htbz_63
        · -- `rest.length < len.toNat` -> `+0x50..+0x74` `BufferUnderflow`
          have hlen_gt : rest.length < len.toNat := by
            have hnot : ¬ (len ≤ BitVec.ofNat 64 rest.length) := by simpa using hbhs_len
            rw [BitVec.le_def, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64)] at hnot
            omega
          have hcan : canErr := Classical.byContradiction fun hnc => by
            obtain ⟨_, len', rest', hdec', hle'⟩ := hnoerr hnc
            rw [hdec_res] at hdec'
            simp only [Except.ok.injEq, Prod.mk.injEq] at hdec'
            rcases hdec' with ⟨rfl, rfl⟩; omega
          have ⟨hm72_phys, hm72_slots⟩ := herr_budget hcan
          have hsub_e := hsub_err hcan
          rw [mergeBytes_of_underflow hdec_res hlen_gt]
          dsimp only []
          sep_rw [maybeZeroCapByteVec_to_spqrByteVecOwn fresh block rb.x1 oldBs]
          have hu160 : ptsToUninit (rb.sp - 224#64) 160 =
              ptsToUninit ((rb.sp - 224#64) + 0#64) (160 - 0) := by rw [BitVec.add_zero]
          rw [hu160,
            uninit_split_at (rb.sp - 224#64) 0 8 160 (by omega) (by omega),
            uninit_split_at (rb.sp - 224#64) 8 8 160 (by omega) (by omega),
            uninit_split_at (rb.sp - 224#64) 16 40 160 (by omega) (by omega),
            hadd0, show BitVec.ofNat 64 (16 + 40) = 56#64 from rfl]
          sym_steps
          refine reaches_materialize_any (rb.sp - 224#64 + 16#64) 40
            (by sep_frame; exact Entails.rfl) fun pad40 hpad40 => ?_
          have hsp8_bd : (rb.sp - 224#64 + 8#64).toNat + (8 + 40) ≤ 2 ^ 64 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : (rb.sp - 224#64).toNat + 8 < 2 ^ 64)]; omega
          have hl8_7 : (leBytes64 0x8000000000000007#64).length = 8 := by simp [leBytes64]
          have hcomb := ptsTo_append_at (rb.sp - 224#64 + 8#64)
            (leBytes64 0x8000000000000007#64) pad40 (by rw [hl8_7, hpad40]; exact hsp8_bd)
          have h8_8 : (rb.sp - 224#64 + 8#64) + BitVec.ofNat 64 (leBytes64 0x8000000000000007#64).length =
              rb.sp - 224#64 + 16#64 := by
            rw [hl8_7, BitVec.add_assoc]; rfl
          rw [h8_8] at hcomb
          apply reaches_swap_first_into_frame
          apply reaches_perm_from_2nd
          · refine bytes_merge_err_from_at_78 heap block rb.x1 rb.x2 slicePtr dataPtr
              (dataPtr + BitVec.ofNat 64 (bs.length - rest.length))
              (BitVec.ofNat 64 rest.length) dq oldBs bs
              (leBytes64 0x8000000000000007#64 ++ pad40)
              physAvail slotsAvail physAvail slotsAvail physNeed slotsNeed subStack allocStackNeed
              rb hsp hsp224 hsub_e hcode hv78 (herr_from hcan)
              (by simp [leBytes64, hpad40])
              (prostKindNonOwning_of_word pad40 (k := 7) (by decide) rfl)
              (by omega) (by omega) (by omega) (by omega) ?_ ?_
            · exact bmSavedRegs_step hs_dec
            · rfl
          · dsimp only [BytesMergeSavedArea]
            refine Entails.trans (show _ ⊢
              (ptsTo (rb.sp - 224#64 + 8#64) .full (leBytes64 0x8000000000000007#64) ∗
                ptsTo (rb.sp - 224#64 + 16#64) .full pad40) ∗ _ by sep_frame; exact Entails.rfl) ?_
            rw [hcomb]
            sep_perm

/-- Unified `AbiCallOk` contract for `prost::encoding::bytes::merge<Vec<u8>, &[u8]>`. -/
theorem prost_bytes_merge_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots freeRefund : Nat → Nat)
    (fresh : Bool) (canErr : Prop)
    (vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64)
    (fromStackNeed dropStackNeed decStackNeed allocStackNeed resStackNeed subStack : Nat)
    (deps : SpqrBytesFromVecDepsU onExit pl ctx heap block freeRefund
      vtEmpty fnDropEmpty vtEven fnDropEven fromStackNeed dropStackNeed)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (physAvail slotsAvail decPhys decSlots resPhys resSlots physNeed slotsNeed : Nat)
    (hsub_dec : decStackNeed ≤ subStack) (hsub_from : fromStackNeed ≤ subStack)
    (hsub_drop : dropStackNeed ≤ subStack) (hsub_alloc : allocStackNeed ≤ subStack)
    (hsub_res : resStackNeed ≤ subStack) (hsub_err : canErr → 32 + allocStackNeed ≤ subStack)
    (hnoerr : ¬ canErr → wt = .lengthDelimited ∧
      ∃ len rest, decodeVarint bs = .ok (len, rest) ∧ len.toNat ≤ rest.length)
    (hdec_budget : decPhys ≤ physNeed ∧ decSlots ≤ slotsNeed)
    (herr_budget : canErr → mallocPhysCost 72 ≤ physNeed ∧ mallocSlotsCost 72 ≤ slotsNeed)
    (hpos_budget : ∀ len rest, decodeVarint bs = .ok (len, rest) → len ≠ 0#64 →
      len.toNat ≤ rest.length →
      len.toNat ≤ maxReq ∧ allocPhys len.toNat + resPhys ≤ physNeed ∧
        allocSlots len.toNat + resSlots ≤ slotsNeed)
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoVarintCodeCtx pl)
    (hdec_call : AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
      (prostDecodeVarintSpec heap block bufPtrPtr slicePtr dataPtr dq bs
        physAvail slotsAvail decPhys decSlots decStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed))
    (hreserve : ∀ len rest, decodeVarint bs = .ok (len, rest) → len ≠ 0#64 →
      len.toNat ≤ rest.length → ∀ (oldPtr : BitVec 64) (oldCap : Nat),
      (fresh = true → oldCap = 0) → oldCap < len.toNat →
      AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
        (spqrVecU8ReserveUnifiedSpec heap block vecPtr oldPtr oldCap len.toNat
          (physAvail - allocPhys len.toNat) (slotsAvail - allocSlots len.toNat)
          resPhys resSlots resStackNeed))
    (hmemcpy : ∀ (dqSrc : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs))
    (herr_from : canErr → ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa0 sa0 : Nat),
      AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
        (prostDecodeErrorFromSpec heap block kindPtr .full kindBytes pa0 sa0 allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr bytesMergeAtom.id) ctx
      (prostBytesMergeUnifiedSpec fresh heap block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
        physAvail slotsAvail physNeed slotsNeed (224 + subStack)) :=
  prost_bytes_merge_unified_of_code heap block maxReq allocPhys allocSlots freeRefund fresh canErr
    vtEmpty fnDropEmpty vtEven fnDropEven
    fromStackNeed dropStackNeed decStackNeed allocStackNeed resStackNeed subStack
    (BytesFromVecCodeDepsU.ofSpqrU deps) wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
    physAvail slotsAvail decPhys decSlots resPhys resSlots physNeed slotsNeed
    hsub_dec hsub_from hsub_drop hsub_alloc hsub_res hsub_err hnoerr hdec_budget herr_budget hpos_budget
    (ctx_code_bytes_merge hctx) hpl.ven_bytes_merge
    hdec_call hshim halloc hreserve hmemcpy herr_from

private theorem vec_u8_reserve_of_fresh_grow {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap addLen maxReq physAvail slotsAvail extStackNeed : Nat)
    (hfresh : AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (doReserveFreshSpec m.Heap m.Block selfPtr oldPtr 1 1 physAvail slotsAvail extStackNeed))
    (hgrow : AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr 1 1 oldCap [] physAvail slotsAvail extStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (spqrVecU8ReserveSpec m.Heap m.Block selfPtr oldPtr oldCap 0 addLen maxReq []
        physAvail slotsAvail extStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [spqrVecU8ReserveSpec]
  refine reaches_pure_4th fun ⟨hx0, hself16, hx1, hx2, hx3, hx4, _, hold63, holdNe,
      hadd, h2cap, h8, hmax, hpa, hsa⟩ => ?_
  have hmax63 : maxReq < 2 ^ 63 := by
    have hlt : MAX_MALLOC_REQ < 2 ^ 63 := by decide
    omega
  have hx12 : rb.x1.toNat + rb.x2.toNat = addLen := by
    rw [hx1, hx2, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : addLen < 2 ^ 64)]; omega
  let newCap := rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat)
  have hnc_le : newCap ≤ maxReq :=
    rawVecGrowCapGen_le_of_bounds (by omega) (by omega) (show rawVecMinNonZeroCap 1 ≤ maxReq by
      change 8 ≤ maxReq; omega)
  have hnc_ge : addLen ≤ newCap := by
    have h := rawVecGrowCapGen_ge_req 1 oldCap (rb.x1.toNat + rb.x2.toNat); omega
  have hnc_pos : 1 ≤ newCap := rawVecGrowCapGen_pos 1 oldCap _
  by_cases hcap0 : oldCap = 0
  · subst hcap0
    have hrun := hfresh rb (112 + extStackNeed) hsp (Nat.le_refl _)
    refine Reaches.conseq ?_ ?_ hrun
    · dsimp only [doReserveFreshSpec]
      have hp : rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
          rb.x3 = BitVec.ofNat 64 1 ∧ rb.x4 = BitVec.ofNat 64 1 ∧
          1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧ 1 * newCap ≤ MAX_MALLOC_REQ ∧
          mallocPhysCost (1 * newCap) ≤ physAvail ∧ mallocSlotsCost (1 * newCap) ≤ slotsAvail := by
        rw [Nat.one_mul]
        exact ⟨hx0, hself16, hx3, hx4, Nat.le_refl _, by omega, Nat.le_refl _,
          Nat.le_trans hnc_le hmax,
          Nat.le_trans (mallocPhysCost_le_reserveStepPhys hnc_le) hpa,
          Nat.le_trans (mallocSlotsCost_le_32 newCap) (by omega)⟩
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left hp Entails.rfl))))
      simp only [↓reduceIte]; sep_perm
    · intro pc'; dsimp only [doReserveFreshSpec]
      refine sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      refine sepExists_elim fun newPtr => pure_sepConj_elim_left fun ⟨hne, _, _, hbd⟩ => ?_
      simp only [Nat.one_mul] at hbd ⊢
      refine Entails.trans ?_ (sepExists_intro _ newCap)
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      refine Entails.trans ?_ (sepExists_intro _ (physAvail - mallocPhysCost newCap))
      refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - mallocSlotsCost newCap))
      have hpc : mallocPhysCost newCap ≤ reserveStepPhys maxReq :=
        mallocPhysCost_le_reserveStepPhys hnc_le
      have hsc : mallocSlotsCost newCap ≤ 32 := mallocSlotsCost_le_32 newCap
      refine pure_sepConj_intro_left ⟨by omega, hnc_pos, by omega, hne, hbd, by omega, by omega⟩ ?_
      rw [AtomSep.ptsTo_nil newPtr .full]
      simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero]
      sep_perm
  · have hcap_pos : 1 ≤ oldCap := by omega
    have hrun := hgrow rb (112 + extStackNeed) hsp (Nat.le_refl _)
    refine Reaches.conseq ?_ ?_ hrun
    · dsimp only [doReserveGrowSpec]
      have hp : rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
          rb.x3 = BitVec.ofNat 64 1 ∧ rb.x4 = BitVec.ofNat 64 1 ∧
          1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
          ([] : List (BitVec 8)).length ≤ 1 * oldCap ∧ 1 * newCap ≤ MAX_MALLOC_REQ ∧
          reallocPhysCost (1 * newCap) ≤ physAvail ∧ reallocSlotsCost (1 * newCap) ≤ slotsAvail := by
        simp only [Nat.one_mul]
        exact ⟨hx0, hself16, hx3, hx4, Nat.le_refl _, by omega, Nat.le_refl _,
          hcap_pos, holdNe, Nat.zero_le _, Nat.le_trans hnc_le hmax,
          Nat.le_trans (reallocPhysCost_le_reserveStepPhys hnc_le) hpa,
          Nat.le_trans (reallocSlotsCost_le_36 newCap) hsa⟩
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left hp Entails.rfl))))
      simp only [hcap0, ↓reduceIte, Nat.one_mul]; sep_perm
    · intro pc'; dsimp only [doReserveGrowSpec]
      refine sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      refine sepExists_elim fun newPtr => pure_sepConj_elim_left fun ⟨hne, _, _, hbd⟩ => ?_
      simp only [Nat.one_mul] at hbd ⊢
      refine Entails.trans ?_ (sepExists_intro _ newCap)
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      refine Entails.trans ?_
        (sepExists_intro _ (physAvail - reallocPhysCost newCap + freePhysRefund oldCap))
      refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - reallocSlotsCost newCap))
      have hpc : reallocPhysCost newCap ≤ reserveStepPhys maxReq :=
        reallocPhysCost_le_reserveStepPhys hnc_le
      have hsc : reallocSlotsCost newCap ≤ 36 := reallocSlotsCost_le_36 newCap
      refine pure_sepConj_intro_left ⟨by omega, hnc_pos, by omega, hne, hbd, by omega, by omega⟩ ?_
      sep_perm

/-- Single-atom `AbiCallOk` contract for `prost::encoding::bytes::merge<Vec<u8>, &[u8]>`,
taking only `bytesMergeAtom`'s `CodeAtomLoaded`, its veneer checks, and direct `AbiCallOk` contracts
for its callees (`decode_varint`, `do_reserve_and_handle`, `Bytes::from`, allocator, `memcpy`,
`DecodeError::from`). -/
theorem prost_bytes_merge_of_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64)
    (fromStackNeed dropStackNeed allocStackNeed : Nat)
    (deps : BytesFromVecCodeDeps onExit pl ctx m.Heap m.Block
      vtEmpty fnDropEmpty vtEven fnDropEven fromStackNeed dropStackNeed)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hmax : max 72 (2 * bs.length) ≤ MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded bytesMergeAtom pl)
    (hven : veneersNone pl bytesMergeAtom.id bytesMergeOffs = true)
    (hdec_varint : bs.length < 2 ^ 64 →
      AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
        (prostDecodeVarintSpec m.Heap m.Block bufPtrPtr slicePtr dataPtr dq bs
          physAvail slotsAvail (mallocPhysCost 72) (mallocSlotsCost 72) (160 + allocStackNeed)))
    (hreserve_fresh : ∀ (oldP : BitVec 64) (pa0 sa0 : Nat),
      AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
        (doReserveFreshSpec m.Heap m.Block vecPtr oldP 1 1 pa0 sa0 allocStackNeed))
    (hreserve_grow : ∀ (oldP : BitVec 64) (oldCap pa0 sa0 : Nat),
      AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
        (doReserveGrowSpec m.Heap m.Block vecPtr oldP 1 1 oldCap [] pa0 sa0 allocStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ pa0 sa0 : Nat, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa0 sa0 allocStackNeed))
    (hmemcpy : ∀ (dqSrc : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs))
    (herr_from : ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa0 sa0 : Nat),
      AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
        (prostDecodeErrorFromSpec m.Heap m.Block kindPtr .full kindBytes pa0 sa0 allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr bytesMergeAtom.id) ctx
      (prostBytesMergeSpec m.Heap m.Block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
        physAvail slotsAvail
        (2 * reserveStepPhys (max 72 (2 * bs.length))) 72
        (224 + max (160 + allocStackNeed) (max fromStackNeed dropStackNeed))) := by
  have hm72_p : mallocPhysCost 72 ≤ reserveStepPhys (max 72 (2 * bs.length)) :=
    mallocPhysCost_le_reserveStepPhys (Nat.le_max_left _ _)
  have hm72_s : mallocSlotsCost 72 ≤ 32 := mallocSlotsCost_le_32 72
  have hbs64 : bs.length < 2 ^ 64 := by
    have : 2 * bs.length ≤ MAX_MALLOC_REQ := Nat.le_trans (Nat.le_max_right _ _) hmax
    unfold MAX_MALLOC_REQ at this; omega
  refine prost_bytes_merge_unified_of_code m.Heap m.Block MAX_MALLOC_REQ
    mallocPhysCost mallocSlotsCost freePhysRefund false True
    vtEmpty fnDropEmpty vtEven fnDropEven
    fromStackNeed dropStackNeed (160 + allocStackNeed) allocStackNeed (112 + allocStackNeed)
    (max (160 + allocStackNeed) (max fromStackNeed dropStackNeed))
    deps.toU wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
    physAvail slotsAvail (mallocPhysCost 72) (mallocSlotsCost 72)
    (reserveStepPhys (max 72 (2 * bs.length))) 36
    (2 * reserveStepPhys (max 72 (2 * bs.length))) 72
    (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    (Nat.le_trans (by omega : allocStackNeed ≤ 160 + allocStackNeed) (Nat.le_max_left _ _))
    (Nat.le_trans (by omega : 112 + allocStackNeed ≤ 160 + allocStackNeed) (Nat.le_max_left _ _))
    (fun _ => Nat.le_trans (by omega : 32 + allocStackNeed ≤ 160 + allocStackNeed) (Nat.le_max_left _ _))
    (fun h => absurd trivial h)
    ⟨by omega, by omega⟩ (fun _ => ⟨by omega, by omega⟩)
    (fun len rest hdec _ hle => by
      obtain ⟨_, hr⟩ := drop_offset_of_decodeVarint_ok hdec
      have hr_le : rest.length ≤ bs.length := by rw [hr, List.length_drop]; omega
      have hmp := mallocPhysCost_le_reserveStepPhys (req := len.toNat) (maxReq := max 72 (2 * bs.length)) (by omega)
      have hms := mallocSlotsCost_le_32 len.toNat
      exact ⟨by omega, by omega, by omega⟩)
    hcode hven (hdec_varint hbs64) hshim (halloc physAvail slotsAvail)
    (fun len rest hdec _ hle oldPtr oldCap _ hold_lt => by
      obtain ⟨_, hr⟩ := drop_offset_of_decodeVarint_ok hdec
      have hr_le : rest.length ≤ bs.length := by rw [hr, List.length_drop]; omega
      let pa1 := physAvail - mallocPhysCost len.toNat
      let sa1 := slotsAvail - mallocSlotsCost len.toNat
      refine AbiCallOk.conseq
        (spec := spqrVecU8ReserveSpec m.Heap m.Block vecPtr oldPtr oldCap 0 len.toNat
          (max 72 (2 * bs.length)) [] pa1 sa1 allocStackNeed)
        (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_)
        (vec_u8_reserve_of_fresh_grow m vecPtr oldPtr oldCap len.toNat
          (max 72 (2 * bs.length)) pa1 sa1 allocStackNeed
          (hreserve_fresh oldPtr pa1 sa1) (hreserve_grow oldPtr oldCap pa1 sa1))
      · dsimp only [spqrVecU8ReserveUnifiedSpec, spqrVecU8ReserveSpec, pa1, sa1]
        rw [reserve_empty_tail_eq m.Block oldPtr oldCap]
        simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero]
        refine pure_sepConj_elim_left fun ⟨hx0, hv16, hx1, hx2, hx3, hx4, h63, hne, hlt, hp, hs⟩ => ?_
        exact pure_sepConj_intro_left ⟨hx0, hv16, hx1, hx2, hx3, hx4, Nat.zero_le _, h63, hne,
          by omega, by omega, by omega, hmax, hp, hs⟩ Entails.rfl
      · dsimp only [spqrVecU8ReserveUnifiedSpec, spqrVecU8ReserveSpec, pa1, sa1]
        refine AtomSep.sepExists_elim fun newCap => AtomSep.sepExists_elim fun newPtr =>
          AtomSep.sepExists_elim fun pa' => AtomSep.sepExists_elim fun sa' =>
            pure_sepConj_elim_left fun ⟨hge, _, h63, hne, hbd, hp, hs⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ newCap)
        refine Entails.trans ?_ (sepExists_intro _ newPtr)
        refine Entails.trans ?_ (sepExists_intro _ pa')
        refine Entails.trans ?_ (sepExists_intro _ sa')
        refine pure_sepConj_intro_left ⟨by omega, h63, hne, hbd, hp, hs⟩ ?_
        simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero, AtomSep.ptsTo_nil]
        sep_perm)
    hmemcpy (fun _ => herr_from)

/-- Top-level `AbiCallOk` contract for `prost::encoding::bytes::merge<Vec<u8>, &[u8]>`. -/
theorem prost_bytes_merge_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64)
    (fromStackNeed dropStackNeed allocStackNeed : Nat)
    (deps : SpqrBytesFromVecDeps onExit pl ctx m.Heap m.Block
      vtEmpty fnDropEmpty vtEven fnDropEven fromStackNeed dropStackNeed)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hmax : max 72 (2 * bs.length) ≤ MAX_MALLOC_REQ)
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoVarintCodeCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ pa0 sa0 : Nat, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa0 sa0 allocStackNeed))
    (hrealloc : ∀ (oldP : BitVec 64) (curB : List (BitVec 8)) (oldReq pa0 sa0 : Nat),
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec m.Heap m.Block oldP curB oldReq pa0 sa0 allocStackNeed))
    (hmemcpy : ∀ (dqSrc : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs))
    (herr_from : ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa0 sa0 : Nat),
      AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
        (prostDecodeErrorFromSpec m.Heap m.Block kindPtr .full kindBytes pa0 sa0 allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr bytesMergeAtom.id) ctx
      (prostBytesMergeSpec m.Heap m.Block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
        physAvail slotsAvail
        (2 * reserveStepPhys (max 72 (2 * bs.length))) 72
        (224 + max (160 + allocStackNeed) (max fromStackNeed dropStackNeed))) := by
  have hm72_p : mallocPhysCost 72 ≤ reserveStepPhys (max 72 (2 * bs.length)) :=
    mallocPhysCost_le_reserveStepPhys (Nat.le_max_left _ _)
  have hm72_s : mallocSlotsCost 72 ≤ 32 := mallocSlotsCost_le_32 72
  have hbs64 : bs.length < 2 ^ 64 := by
    have : 2 * bs.length ≤ MAX_MALLOC_REQ := Nat.le_trans (Nat.le_max_right _ _) hmax
    unfold MAX_MALLOC_REQ at this; omega
  refine prost_bytes_merge_unified_atom_ok m.Heap m.Block MAX_MALLOC_REQ
    mallocPhysCost mallocSlotsCost freePhysRefund false True
    vtEmpty fnDropEmpty vtEven fnDropEven
    fromStackNeed dropStackNeed (160 + allocStackNeed) allocStackNeed (112 + allocStackNeed)
    (max (160 + allocStackNeed) (max fromStackNeed dropStackNeed))
    (AutoArm64W1S3Base.SpqrBytesFromVecDeps.toU deps) wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
    physAvail slotsAvail (mallocPhysCost 72) (mallocSlotsCost 72)
    (reserveStepPhys (max 72 (2 * bs.length))) 36
    (2 * reserveStepPhys (max 72 (2 * bs.length))) 72
    (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    (Nat.le_trans (by omega : allocStackNeed ≤ 160 + allocStackNeed) (Nat.le_max_left _ _))
    (Nat.le_trans (by omega : 112 + allocStackNeed ≤ 160 + allocStackNeed) (Nat.le_max_left _ _))
    (fun _ => Nat.le_trans (by omega : 32 + allocStackNeed ≤ 160 + allocStackNeed) (Nat.le_max_left _ _))
    (fun h => absurd trivial h)
    ⟨by omega, by omega⟩ (fun _ => ⟨by omega, by omega⟩)
    (fun len rest hdec _ hle => by
      obtain ⟨_, hr⟩ := drop_offset_of_decodeVarint_ok hdec
      have hr_le : rest.length ≤ bs.length := by rw [hr, List.length_drop]; omega
      have hmp := mallocPhysCost_le_reserveStepPhys (req := len.toNat) (maxReq := max 72 (2 * bs.length)) (by omega)
      have hms := mallocSlotsCost_le_32 len.toNat
      exact ⟨by omega, by omega, by omega⟩)
    hpl hctx
    (prost_decode_varint_atom_ok m.Heap m.Block bufPtrPtr slicePtr dataPtr dq bs
      physAvail slotsAvail allocStackNeed hbs64 hpl hctx herr_from)
    hshim (halloc physAvail slotsAvail)
    (fun len rest hdec _ hle oldPtr oldCap _ hold_lt => by
      obtain ⟨_, hr⟩ := drop_offset_of_decodeVarint_ok hdec
      have hr_le : rest.length ≤ bs.length := by rw [hr, List.length_drop]; omega
      let pa1 := physAvail - mallocPhysCost len.toNat
      let sa1 := slotsAvail - mallocSlotsCost len.toNat
      refine AbiCallOk.conseq
        (spec := spqrVecU8ReserveSpec m.Heap m.Block vecPtr oldPtr oldCap 0 len.toNat
          (max 72 (2 * bs.length)) [] pa1 sa1 allocStackNeed)
        (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_)
        (spqr_vec_u8_reserve_atom_ok m vecPtr oldPtr oldCap 0 len.toNat
          (max 72 (2 * bs.length)) [] pa1 sa1 allocStackNeed
          hpl hctx hshim (halloc pa1 sa1) (fun oldReq => hrealloc oldPtr [] oldReq pa1 sa1))
      · dsimp only [spqrVecU8ReserveUnifiedSpec, spqrVecU8ReserveSpec, pa1, sa1]
        rw [reserve_empty_tail_eq m.Block oldPtr oldCap]
        simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero]
        refine pure_sepConj_elim_left fun ⟨hx0, hv16, hx1, hx2, hx3, hx4, h63, hne, hlt, hp, hs⟩ => ?_
        exact pure_sepConj_intro_left ⟨hx0, hv16, hx1, hx2, hx3, hx4, Nat.zero_le _, h63, hne,
          by omega, by omega, by omega, hmax, hp, hs⟩ Entails.rfl
      · dsimp only [spqrVecU8ReserveUnifiedSpec, spqrVecU8ReserveSpec, pa1, sa1]
        refine AtomSep.sepExists_elim fun newCap => AtomSep.sepExists_elim fun newPtr =>
          AtomSep.sepExists_elim fun pa' => AtomSep.sepExists_elim fun sa' =>
            pure_sepConj_elim_left fun ⟨hge, _, h63, hne, hbd, hp, hs⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ newCap)
        refine Entails.trans ?_ (sepExists_intro _ newPtr)
        refine Entails.trans ?_ (sepExists_intro _ pa')
        refine Entails.trans ?_ (sepExists_intro _ sa')
        refine pure_sepConj_intro_left ⟨by omega, h63, hne, hbd, hp, hs⟩ ?_
        simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero, AtomSep.ptsTo_nil]
        sep_perm)
    hmemcpy (fun _ => herr_from)

end LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMerge
