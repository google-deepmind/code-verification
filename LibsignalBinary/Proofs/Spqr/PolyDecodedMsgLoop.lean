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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyEval -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScanDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgAccum -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgInterpClean -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgInterp -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgEvalStep -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyDecoder::decoded_message` Main Reconstruction Loop (`PolyDecodedMsgLoop`)

Proves the `0 .. ptsNeeded` message-reconstruction loop (`0x224 .. 0x608`) inside
`<PolyDecoder as Decoder>::decoded_message`, matching `PolyDecoder.decodedMessageLoop` across
direct `SortedSet<Pt>::binary_search` hits, cached `Poly::compute_at` hits, and uncached
`Poly::lagrange_interpolate` + `Poly::compute_at` misses for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyDecodedMsgLoop

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  ptsTo ptsToU16 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc pure_sepConj_intro_left sepExists_intro ptsTo_append)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (AllocIface)
open CryptoVerification.LibsignalSpqrV1 (GF16 Pt Poly SortedSetPt PolyDecoder u16ToBeBytes)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord ptListLeBytes
  ptListLeBytes_length PolyOwn SpqrFlatVecOwn)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyDecoderDecodedMsgAtom polyLagrangePrepAtom
  polyLagrangeCompAtom polyComputeAtAtom SortedSetPtWf PolyDecoderWf
  hwBisectLoop hwBinarySearch_eq_spec ptListLeBytes_append)
open LibsignalBinary.Proofs.Spqr.PolyEval (polyComputeAtVal polyComputeAtPhysNeedGen
  polyComputeAtPhysCostGen polyComputeAtSlotsCostGen)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase (nec_bounds_of_idx_lt polyLagrangeInterpVal
  polyLagrangeInterpVal_length lagrangeInterpolate_eq_ok
  SpqrPolyDecodedMsgPlacement SpqrDecodedMsgDeps SortedSetPtWithPtr SortedSetSliceWithPtrs
  sortedSetSliceWithPtrs_focus PtRefSliceOwn OptPolyOwn OptPolySliceOwn optPolySliceOwn_focus
  countNone_set_some d8To15)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgScanDrop (bv_add_ofNat_add reaches_frame_regs)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgAccum (compStepAbiSpec)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgInterpClean (prepRawAbiSpec ands_15_ofNat)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgInterp (interp_cache_miss_from_2a4)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgEvalStep (evalStepAbiSpec umaddl24_eq
  lsr4_w32_trunc16 lsr8_w32_u16_trunc8 zext64_u16_trunc8 ptsTo_pt_focus with_optPolyOwn_some
  decoded_msg_bisect_loop decoded_msg_push_be_from_5c0 decoded_msg_eval_and_push_from_594)

private theorem ptsTo_pt_split_take (bufPtr : BitVec 64) (dq : Dfrac) (vec : List Pt) (nec : Nat)
    (hnec : nec ≤ vec.length) (hbnd : vec.length * 4 ≤ 2 ^ 64) :
    ptsTo bufPtr dq (ptListLeBytes vec) =
      (ptsTo bufPtr dq (ptListLeBytes (vec.take nec)) ∗
        ptsTo (bufPtr + BitVec.ofNat 64 (nec * 4)) dq (ptListLeBytes (vec.drop nec))) := by
  have hl1 : (ptListLeBytes (vec.take nec)).length = nec * 4 := by
    rw [ptListLeBytes_length, List.length_take_of_le hnec]
  have hl2 : (ptListLeBytes (vec.drop nec)).length = (vec.length - nec) * 4 := by
    rw [ptListLeBytes_length, List.length_drop]
  conv => lhs; rw [← List.take_append_drop nec vec]
  rw [ptListLeBytes_append, ptsTo_append (by omega), hl1]

private theorem lsl2_bIdx_eq {bIdx : Nat} (hb : bIdx * 4 < 2 ^ 64) :
    (BitVec.ofNat 64 bIdx) <<< 2 = BitVec.ofNat 64 (bIdx * 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : bIdx < 2 ^ 64), show bIdx * 2 ^ 2 = bIdx * 4 by omega,
    Nat.mod_eq_of_lt hb]

private theorem nec_le_ptsNeeded {dec : PolyDecoder} {poly : Nat} (hpos : 1 ≤ dec.ptsNeeded) :
    dec.necessaryPoints poly ≤ dec.ptsNeeded := by
  dsimp [PolyDecoder.necessaryPoints]
  split <;> omega

private theorem lsr4_ubfm_trunc16 (idx : Nat) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) >>> 4))
      else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
        BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.ofNat 64 idx)).sshiftRight 4)
      else
        BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) >>> 4 &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 28 - 1)))))).truncate 16 =
    BitVec.ofNat 16 (idx / 16) := by
  have heq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  rw [heq]; simp only [↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hbit := congrArg (fun w => w.getLsbD k) (lsr4_w32_trunc16 idx)
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight] at hbit ⊢
  repeat rw [decide_eq_true (by omega)] at hbit
  repeat rw [decide_eq_true (by omega)]
  simpa only [Bool.true_and] using hbit

private theorem lsr8_ubfm_u16_trunc8 (v : BitVec 16) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 v >>> 8))
      else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
        BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 v).sshiftRight 8)
      else
        BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 v >>> 8 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 24 - 1)))))).truncate 8 =
    (v >>> 8).setWidth 8 := by
  have heq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  rw [heq]; simp only [↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight]
  repeat rw [decide_eq_true (by omega)]
  simp only [Bool.true_and]

private theorem with_sortedSetPtWithPtr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (block : BitVec 64 → Nat → SepProp) (slotPtr bufPtr : BitVec 64)
    (dq : Dfrac) (s : SortedSetPt) {ctx : SepProp} {rb : MachineRegs} {R frame : SepProp}
    {post : BitVec 64 → SepProp}
    (hpre : R ⊢ SortedSetPtWithPtr block slotPtr dq s bufPtr ∗ frame)
    (hk : ∀ cap : Nat,
      (slotPtr.toNat + 24 ≤ 2 ^ 64 ∧ s.vec.length ≤ cap ∧ cap < 2 ^ 63 ∧ cap * 4 < 2 ^ 63 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat % 2 = 0 ∧ bufPtr.toNat + cap * 4 ≤ 2 ^ 64) →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗
        (ptsToU64 slotPtr dq (BitVec.ofNat 64 cap) ∗
          ptsToU64 (slotPtr + 8#64) dq bufPtr ∗
          ptsToU64 (slotPtr + 16#64) dq (BitVec.ofNat 64 s.vec.length) ∗
          (if cap = 0 then Carbon.emp
           else ptsTo bufPtr dq (ptListLeBytes s.vec) ∗
             (if dq = .full
              then ptsToUninit (bufPtr + BitVec.ofNat 64 (s.vec.length * 4))
                ((cap - s.vec.length) * 4) ∗ block bufPtr (cap * 4)
              else Carbon.emp)) ∗ frame)) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := by
  refine Reaches.mono_pre
    (P' := SortedSetPtWithPtr block slotPtr dq s bufPtr ∗ (ctx ∗ regsOwn rb ∗ frame))
    (by sep_rw [hpre]; sep_perm) ?_
  unfold SortedSetPtWithPtr; dsimp only
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun cap => ?_
  refine Reaches.assert_pure
    (Entails.trans (Carbon.sepConj_elim_left _ _) (Carbon.sepConj_elim_left _ _))
    fun hpure => ?_
  have hdrop : (⌜slotPtr.toNat + 24 ≤ 2 ^ 64 ∧ s.vec.length ≤ cap ∧ cap < 2 ^ 63 ∧
      cap * 4 < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 2 = 0 ∧ bufPtr.toNat + cap * 4 ≤ 2 ^ 64⌝ ∗
      ptsToU64 slotPtr dq (BitVec.ofNat 64 cap)) ⊢
      ptsToU64 slotPtr dq (BitVec.ofNat 64 cap) := Carbon.sepConj_elim_right _ _
  exact Reaches.mono_pre (by sep_rw [hdrop]; sep_perm) (hk cap hpure)

private theorem with_optPolyOwn_none {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (block : BitVec 64 → Nat → SepProp) (slotPtr : BitVec 64)
    {ctx : SepProp} {rb : MachineRegs} {R frame : SepProp} {post : BitVec 64 → SepProp}
    (hpre : R ⊢ OptPolyOwn block slotPtr none ∗ frame)
    (hk : slotPtr.toNat + 24 ≤ 2 ^ 64 →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗
        (ptsToU64 slotPtr .full vecNoneNicheWord ∗ ptsToUninit (slotPtr + 8#64) 16 ∗ frame)) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := by
  refine Reaches.mono_pre (P' := OptPolyOwn block slotPtr none ∗ (ctx ∗ regsOwn rb ∗ frame))
    (by sep_rw [hpre]; sep_perm) ?_
  dsimp only [OptPolyOwn]
  refine Reaches.assert_pure
    (Entails.trans (Carbon.sepConj_elim_left _ _) (Carbon.sepConj_elim_left _ _))
    fun hs24 => ?_
  have hdrop : (⌜slotPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToU64 slotPtr .full vecNoneNicheWord) ⊢
      ptsToU64 slotPtr .full vecNoneNicheWord := Carbon.sepConj_elim_right _ _
  exact Reaches.mono_pre (by sep_rw [hdrop]; sep_perm) (hk hs24)

set_option maxHeartbeats 400000 in
/-- Single iteration (`0x224 .. 0x220`) of the main reconstruction loop. -/
private theorem decoded_msg_iter_from_224 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (D : SpqrDecodedMsgDeps onExit pl ctx)
    (rb0 rb_cur : MachineRegs) (selfPtr pvBufPtr outBufPtr : BitVec 64)
    (dqDec : Dfrac) (dec : PolyDecoder) (bps : List (BitVec 64))
    (pvRefs : List (BitVec 64 × Nat)) (pointsVecs : List (List Pt))
    (rem idx : Nat) (polys polysFin : List (Option Poly)) (out outFin : List (BitVec 8))
    (physCur slotsCur physFloor slotsFloor
      interpPhysStep interpSlotsStep evalPhysPeak evalPhysStep evalSlotsStep
      stackRem prepSN compSN evalSN : Nat)
    (storageInv rest : SepProp) (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hprep_ok : ∀ ptsPtr pts pa sa,
      AbiCallOk onExit (pl.atomAddr polyLagrangePrepAtom.id) ctx
        (prepRawAbiSpec D.A ((rb0.sp - 720#64) + 0x240#64) ptsPtr dqDec pts pa sa prepSN storageInv))
    (hcomp_ok : ∀ workPtr ptsPtr pts k, k < pts.length →
      AbiCallOk onExit (pl.atomAddr polyLagrangeCompAtom.id) ctx
        (compStepAbiSpec workPtr ptsPtr dqDec pts k compSN storageInv))
    (heval_ok : ∀ coeffsPtr p x pa sa,
      AbiCallOk onExit (pl.atomAddr polyComputeAtAtom.id) ctx
        (evalStepAbiSpec D.A coeffsPtr p x pa sa evalSN storageInv))
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (hself_bnd : selfPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hpv_bnd : pvBufPtr.toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outBufPtr.toNat + 2 * dec.ptsNeeded ≤ 2 ^ 64)
    (hst_alloc : D.A.allocStackNeed ≤ stackRem) (hst_dealloc : D.A.freeStackNeed ≤ stackRem)
    (hst_prep : prepSN ≤ stackRem) (hst_comp : compSN ≤ stackRem) (hst_eval : evalSN ≤ stackRem)
    (h16 : dec.pts.length = 16) (hwf : PolyDecoderWf dec)
    (hmax8 : 8 ≤ D.A.maxReq) (hreq : 2 * dec.ptsNeeded ≤ D.A.maxReq)
    (hmax_nec : ∀ k < 16, 2 * (dec.necessaryPoints k + 1) ≤ D.A.maxReq)
    (hinterp_p : ∀ k < 16, 1 ≤ dec.necessaryPoints k →
      D.A.allocPhys (2 * dec.necessaryPoints k) + D.A.allocPhys (2 * (dec.necessaryPoints k + 1)) +
        D.A.allocPhys (2 * (dec.necessaryPoints k + 1)) ≤ interpPhysStep)
    (hinterp_s : ∀ k < 16, 1 ≤ dec.necessaryPoints k →
      D.A.allocSlots (2 * dec.necessaryPoints k) + D.A.allocSlots (2 * (dec.necessaryPoints k + 1)) +
        D.A.allocSlots (2 * (dec.necessaryPoints k + 1)) ≤ interpSlotsStep)
    (heval_need_p : ∀ k < 16,
      polyComputeAtPhysNeedGen D.A.allocPhys D.A.reallocPhys (dec.necessaryPoints k) ≤
        evalPhysPeak + evalPhysStep)
    (heval_cost_p : ∀ k < 16,
      polyComputeAtPhysCostGen D.A.allocPhys D.A.reallocPhys D.A.freeRefund (dec.necessaryPoints k) ≤
        evalPhysStep)
    (heval_cost_s : ∀ k < 16,
      polyComputeAtSlotsCostGen D.A.allocSlots D.A.reallocSlots (dec.necessaryPoints k) ≤
        evalSlotsStep)
    (hbp16 : bps.length = 16) (hpvr16 : pvRefs.length = 16) (hpv16 : pointsVecs.length = 16)
    (hpvr_eq : ∀ k < 16, pvRefs.getD k (0#64, 0) = (bps.getD k 0#64, dec.necessaryPoints k))
    (hpv_eq : ∀ k < 16,
      pointsVecs.getD k [] = (dec.pts.getD k SortedSetPt.new).vec.take (dec.necessaryPoints k) ∧
      dec.necessaryPoints k ≤ (dec.pts.getD k SortedSetPt.new).vec.length)
    (hsum : idx + (rem + 1) = dec.ptsNeeded)
    (hout_len : out.length = 2 * idx) (hpl16 : polys.length = 16)
    (hpl_inv : ∀ k < 16, ∀ p : Poly,
      polys.getD k none = some p → p.coefficients.length = dec.necessaryPoints k)
    (hloop_eq : dec.decodedMessageLoop pointsVecs idx (rem + 1) polys out = .ok (polysFin, outFin))
    (hphys_inv : physFloor + (polys.filter Option.isNone).length * interpPhysStep +
      evalPhysPeak + evalPhysStep * (rem + 1) ≤ physCur)
    (hslots_inv : slotsFloor + interpSlotsStep * (polys.filter Option.isNone).length +
      evalSlotsStep * (rem + 1) ≤ slotsCur)
    (hx20 : rb_cur.x20 = selfPtr)
    (hx22 : rb_cur.x22 = BitVec.ofNat 64 idx)
    (hx23 : rb_cur.x23 = BitVec.ofNat 64 (2 * idx))
    (hx24 : rb_cur.x24 = BitVec.ofNat 64 dec.ptsNeeded)
    (hx25 : rb_cur.x25 = 24#64)
    (hx26 : rb_cur.x26 = (rb0.sp - 720#64) + 0x78#64)
    (hx29 : rb_cur.x29 = rb0.sp - 96#64) (hsp : rb_cur.sp = rb0.sp - 720#64)
    (hd8 : d8To15 rb_cur = d8To15 rb0)
    (h_next : ∀ (polys' : List (Option Poly)) (out' : List (BitVec 8))
        (physNext slotsNext : Nat),
      out'.length = 2 * (idx + 1) → polys'.length = 16 →
      (∀ k < 16, ∀ p : Poly,
        polys'.getD k none = some p → p.coefficients.length = dec.necessaryPoints k) →
      dec.decodedMessageLoop pointsVecs (idx + 1) rem polys' out' = .ok (polysFin, outFin) →
      physFloor + (polys'.filter Option.isNone).length * interpPhysStep +
        evalPhysPeak + evalPhysStep * rem ≤ physNext →
      slotsFloor + interpSlotsStep * (polys'.filter Option.isNone).length +
        evalSlotsStep * rem ≤ slotsNext →
      (idx + 1 < dec.ptsNeeded → ∀ rb_next : MachineRegs,
        rb_next.x20 = selfPtr → rb_next.x22 = BitVec.ofNat 64 (idx + 1) →
        rb_next.x23 = BitVec.ofNat 64 (2 * (idx + 1)) → rb_next.x24 = BitVec.ofNat 64 dec.ptsNeeded →
        rb_next.x25 = 24#64 → rb_next.x26 = (rb0.sp - 720#64) + 0x78#64 →
        rb_next.x29 = rb0.sp - 96#64 → rb_next.sp = rb0.sp - 720#64 → d8To15 rb_next = d8To15 rb0 →
        Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x224)
          (ctx ∗ regsOwn rb_next ∗
            (StackBelow (rb0.sp - 720#64) stackRem ∗ ptsToUninit (rb0.sp - 720#64) 0x40 ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x40#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
              ptsToUninit ((rb0.sp - 720#64) + 0x48#64) 0x10 ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x68#64) .full pvBufPtr ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x70#64) .full 16#64 ∗
              OptPolySliceOwn D.A.Block ((rb0.sp - 720#64) + 0x78#64) polys' ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x1f8#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x200#64) .full outBufPtr ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x208#64) .full (BitVec.ofNat 64 (2 * (idx + 1))) ∗
              ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 0x60 ∗ ptsTo outBufPtr .full out' ∗
              ptsToUninit (outBufPtr + BitVec.ofNat 64 (2 * (idx + 1))) (2 * (dec.ptsNeeded - (idx + 1))) ∗
              PtRefSliceOwn pvBufPtr pvRefs ∗ SortedSetSliceWithPtrs D.A.Block selfPtr dqDec dec.pts bps ∗
              storageInv ∗ D.A.Heap physNext slotsNext ∗ rest)) postGoal) ∧
      (idx + 1 = dec.ptsNeeded → ∀ rb_end : MachineRegs,
        rb_end.x29 = rb0.sp - 96#64 → rb_end.sp = rb0.sp - 720#64 → d8To15 rb_end = d8To15 rb0 →
        Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x608)
          (ctx ∗ regsOwn rb_end ∗
            (StackBelow (rb0.sp - 720#64) stackRem ∗ ptsToUninit (rb0.sp - 720#64) 0x40 ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x40#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
              ptsToUninit ((rb0.sp - 720#64) + 0x48#64) 0x10 ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x68#64) .full pvBufPtr ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x70#64) .full 16#64 ∗
              OptPolySliceOwn D.A.Block ((rb0.sp - 720#64) + 0x78#64) polys' ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x1f8#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x200#64) .full outBufPtr ∗
              ptsToU64 ((rb0.sp - 720#64) + 0x208#64) .full (BitVec.ofNat 64 (2 * (idx + 1))) ∗
              ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 0x60 ∗ ptsTo outBufPtr .full out' ∗
              PtRefSliceOwn pvBufPtr pvRefs ∗ SortedSetSliceWithPtrs D.A.Block selfPtr dqDec dec.pts bps ∗
              storageInv ∗ D.A.Heap physNext slotsNext ∗ rest)) postGoal)) :
    Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x224)
      (ctx ∗ regsOwn rb_cur ∗
        (StackBelow (rb0.sp - 720#64) stackRem ∗ ptsToUninit (rb0.sp - 720#64) 0x40 ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x40#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
          ptsToUninit ((rb0.sp - 720#64) + 0x48#64) 0x10 ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x68#64) .full pvBufPtr ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x70#64) .full 16#64 ∗
          OptPolySliceOwn D.A.Block ((rb0.sp - 720#64) + 0x78#64) polys ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x1f8#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x200#64) .full outBufPtr ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x208#64) .full (BitVec.ofNat 64 (2 * idx)) ∗
          ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 0x60 ∗ ptsTo outBufPtr .full out ∗
          ptsToUninit (outBufPtr + BitVec.ofNat 64 (2 * idx)) (2 * (dec.ptsNeeded - idx)) ∗
          PtRefSliceOwn pvBufPtr pvRefs ∗ SortedSetSliceWithPtrs D.A.Block selfPtr dqDec dec.pts bps ∗
          storageInv ∗ D.A.Heap physCur slotsCur ∗ rest)) postGoal := by
  have hrb_eq : rb_cur = { rb_cur with
      x20 := selfPtr, x22 := BitVec.ofNat 64 idx, x23 := BitVec.ofNat 64 (2 * idx),
      x24 := BitVec.ofNat 64 dec.ptsNeeded, x25 := 24#64,
      x26 := (rb0.sp - 720#64) + 0x78#64, x29 := rb0.sp - 96#64, sp := rb0.sp - 720#64 } := by
    clear hd8 h_next
    cases rb_cur; dsimp only at hx20 hx22 hx23 hx24 hx25 hx26 hx29 hsp
    subst hx20 hx22 hx23 hx24 hx25 hx26 hx29 hsp; rfl
  have hreq_max : 2 * dec.ptsNeeded ≤ MAX_MALLOC_REQ := Nat.le_trans hreq D.A.maxReq_le
  have hreq63 : 2 * dec.ptsNeeded < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ] at hreq_max; omega
  have hspF_toNat : (rb0.sp - 720#64).toNat = rb0.sp.toNat - 720 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp0_bnd)]; rfl
  have hspF_align : (rb0.sp - 720#64).toNat % 16 = 0 := by omega
  have h78_bnd : ((rb0.sp - 720#64) + 0x78#64).toNat + 16 * 24 ≤ 2 ^ 64 := by
    have hlt := rb0.sp.isLt
    clear *- hspF_toNat hsp0_bnd hlt
    rw [BitVec.toNat_add, hspF_toNat]; simp only [BitVec.toNat_ofNat]; omega
  set poly := idx % 16
  have hpoly16 : poly < 16 := Nat.mod_lt idx (by decide)
  have hpoly_pts : poly < dec.pts.length := by omega
  have hpts_get : dec.pts[poly]? = some (dec.pts[poly]'hpoly_pts) := List.getElem?_eq_getElem hpoly_pts
  have hpts_getD : dec.pts.getD poly SortedSetPt.new = dec.pts[poly]'hpoly_pts := by
    rw [List.getD_eq_getElem?_getD, hpts_get]; rfl
  obtain ⟨hnec1, _, _, _, hnec_req1⟩ := nec_bounds_of_idx_lt (idx := idx) (by omega) hreq_max
  have hnec_max : 2 * (dec.necessaryPoints poly + 1) ≤ D.A.maxReq := hmax_nec poly hpoly16
  have hnec_req : 2 * dec.necessaryPoints poly ≤ D.A.maxReq := by omega
  have hnec_le_pn : dec.necessaryPoints poly ≤ dec.ptsNeeded := nec_le_ptsNeeded (by omega)
  obtain ⟨hpv_k, hnec_vec⟩ := hpv_eq poly hpoly16
  rw [hpts_getD] at hpv_k hnec_vec
  let sPt := dec.pts[poly]'hpoly_pts
  let bufPtr := bps.getD poly 0#64
  have hwf_k : SortedSetPtWf sPt := hwf _ (List.getElem_mem hpoly_pts)
  have hvec_pos : 1 ≤ sPt.vec.length := Nat.le_trans hnec1 hnec_vec
  set target : Pt := { x := GF16.new (BitVec.ofNat 16 (idx / 16)), y := GF16.ZERO }
  obtain ⟨hb, hbs_eq⟩ := hwBinarySearch_eq_spec hwf_k hvec_pos target
  set bIdx := hwBisectLoop sPt.vec target.x.value 0 sPt.vec.length
  set ptB : Pt := sPt.vec[bIdx]'hb
  have hss_foc := sortedSetSliceWithPtrs_focus D.A.Block dqDec dec.pts bps selfPtr poly
    (by omega) hpoly_pts
    (by rw [h16]; exact Nat.le_trans (Nat.add_le_add_left (by decide : 16 * 24 ≤ 400) _) hself_bnd)
  rw [hpts_getD] at hss_foc
  rw [hrb_eq, hss_foc]; clear hrb_eq
  refine with_sortedSetPtWithPtr D.A.Block (selfPtr + BitVec.ofNat 64 (poly * 24)) bufPtr dqDec sPt
    (by dsimp only [sPt, bufPtr]; sep_cancel; exact Entails.rfl)
    fun cap hpure_ss => ?_
  have ⟨_, hvec_le_cap, _, hcap4_63, _, _, hbuf_bnd⟩ := hpure_ss
  have hcap_ne0 : cap ≠ 0 := by omega
  simp only [hcap_ne0, ↓reduceIte]
  have hrepack_ss :
      (ptsToU64 (selfPtr + BitVec.ofNat 64 (poly * 24)) dqDec (BitVec.ofNat 64 cap) ∗
        ptsToU64 (selfPtr + BitVec.ofNat 64 (poly * 24 + 8)) dqDec bufPtr ∗
        ptsToU64 (selfPtr + BitVec.ofNat 64 (poly * 24 + 16)) dqDec (BitVec.ofNat 64 sPt.vec.length) ∗
        ptsTo bufPtr dqDec (ptListLeBytes sPt.vec) ∗
        (if dqDec = .full
         then ptsToUninit (bufPtr + BitVec.ofNat 64 (sPt.vec.length * 4))
           ((cap - sPt.vec.length) * 4) ∗ D.A.Block bufPtr (cap * 4)
         else Carbon.emp) ∗
        SortedSetSliceWithPtrs D.A.Block selfPtr dqDec (dec.pts.take poly) (bps.take poly) ∗
        SortedSetSliceWithPtrs D.A.Block (selfPtr + BitVec.ofNat 64 ((poly + 1) * 24)) dqDec
          (dec.pts.drop (poly + 1)) (bps.drop (poly + 1))) ⊢
      SortedSetSliceWithPtrs D.A.Block selfPtr dqDec dec.pts bps := by
    rw [hss_foc]
    have hpack_pt :
        (ptsToU64 (selfPtr + BitVec.ofNat 64 (poly * 24)) dqDec (BitVec.ofNat 64 cap) ∗
          ptsToU64 (selfPtr + BitVec.ofNat 64 (poly * 24 + 8)) dqDec bufPtr ∗
          ptsToU64 (selfPtr + BitVec.ofNat 64 (poly * 24 + 16)) dqDec (BitVec.ofNat 64 sPt.vec.length) ∗
          ptsTo bufPtr dqDec (ptListLeBytes sPt.vec) ∗
          (if dqDec = .full
           then ptsToUninit (bufPtr + BitVec.ofNat 64 (sPt.vec.length * 4))
             ((cap - sPt.vec.length) * 4) ∗ D.A.Block bufPtr (cap * 4)
           else Carbon.emp)) ⊢
        SortedSetPtWithPtr D.A.Block (selfPtr + BitVec.ofNat 64 (poly * 24)) dqDec sPt bufPtr := by
      unfold SortedSetPtWithPtr
      refine Entails.trans ?_ (sepExists_intro _ cap)
      simp only [hcap_ne0, ↓reduceIte, bv_add_ofNat_add]
      exact pure_sepConj_intro_left hpure_ss (by sep_perm)
    sep_rw [hpack_pt]; sep_perm
  simp only [bv_add_ofNat_add]
  have hands_poly : BitVec.ofNat 64 idx &&& 0xf#64 = BitVec.ofNat 64 poly :=
    ands_15_ofNat (by omega)
  have hvec_ne0 : BitVec.ofNat 64 sPt.vec.length ≠ 0#64 := by
    intro h0; have ht := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change sPt.vec.length = 0 at ht; omega
  have hfinish_270 : ∀ rb_270 : MachineRegs,
      rb_270.x0 = BitVec.ofNat 64 poly →
      rb_270.x8 = bufPtr + BitVec.ofNat 64 (bIdx * 4) →
      rb_270.x9.truncate 16 = target.x.value →
      rb_270.x20 = selfPtr →
      rb_270.x22 = BitVec.ofNat 64 idx →
      rb_270.x23 = BitVec.ofNat 64 (2 * idx) →
      rb_270.x24 = BitVec.ofNat 64 dec.ptsNeeded →
      rb_270.x25 = 24#64 →
      rb_270.x26 = (rb0.sp - 720#64) + 0x78#64 →
      rb_270.x29 = rb0.sp - 96#64 → rb_270.sp = rb0.sp - 720#64 →
      d8To15 rb_270 = d8To15 rb0 →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x270)
        (ctx ∗ regsOwn rb_270 ∗
          (ptsTo bufPtr dqDec (ptListLeBytes sPt.vec) ∗
            ptsToU64 (selfPtr + BitVec.ofNat 64 (poly * 24)) dqDec (BitVec.ofNat 64 cap) ∗
            ptsToU64 (selfPtr + BitVec.ofNat 64 (poly * 24 + 8)) dqDec bufPtr ∗
            ptsToU64 (selfPtr + BitVec.ofNat 64 (poly * 24 + 16)) dqDec
              (BitVec.ofNat 64 sPt.vec.length) ∗
            (if dqDec = .full
             then ptsToUninit (bufPtr + BitVec.ofNat 64 (sPt.vec.length * 4))
               ((cap - sPt.vec.length) * 4) ∗ D.A.Block bufPtr (cap * 4)
             else Carbon.emp) ∗
            SortedSetSliceWithPtrs D.A.Block selfPtr dqDec (dec.pts.take poly) (bps.take poly) ∗
            SortedSetSliceWithPtrs D.A.Block (selfPtr + BitVec.ofNat 64 ((poly + 1) * 24)) dqDec
              (dec.pts.drop (poly + 1)) (bps.drop (poly + 1)) ∗
            StackBelow (rb0.sp - 720#64) stackRem ∗ ptsToUninit (rb0.sp - 720#64) 0x40 ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x40#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
            ptsToUninit ((rb0.sp - 720#64) + 0x48#64) 0x10 ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x68#64) .full pvBufPtr ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x70#64) .full 16#64 ∗
            OptPolySliceOwn D.A.Block ((rb0.sp - 720#64) + 0x78#64) polys ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x1f8#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x200#64) .full outBufPtr ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x208#64) .full (BitVec.ofNat 64 (2 * idx)) ∗
            ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 0x60 ∗ ptsTo outBufPtr .full out ∗
            ptsToUninit (outBufPtr + BitVec.ofNat 64 (2 * idx)) (2 * (dec.ptsNeeded - idx)) ∗
            PtRefSliceOwn pvBufPtr pvRefs ∗ storageInv ∗ D.A.Heap physCur slotsCur ∗ rest)) postGoal := by
    intro rb_270 hx0_7 hx8_7 hx9_7 h20_7 h22_7 h23_7 h24_7 h25_7 h26_7 h29_7 hsp_7 hd8_7
    have hrb_7 : rb_270 = { rb_270 with
        x0 := BitVec.ofNat 64 poly, x8 := bufPtr + BitVec.ofNat 64 (bIdx * 4),
        x20 := selfPtr, x22 := BitVec.ofNat 64 idx, x23 := BitVec.ofNat 64 (2 * idx),
        x24 := BitVec.ofNat 64 dec.ptsNeeded, x25 := 24#64,
        x26 := (rb0.sp - 720#64) + 0x78#64, x29 := rb0.sp - 96#64, sp := rb0.sp - 720#64 } := by
      clear hd8_7 hx9_7 h_next hrepack_ss; cases rb_270
      dsimp only at hx0_7 hx8_7 h20_7 h22_7 h23_7 h24_7 h25_7 h26_7 h29_7 hsp_7
      subst hx0_7 hx8_7 h20_7 h22_7 h23_7 h24_7 h25_7 h26_7 h29_7 hsp_7; rfl
    have hpt_foc := ptsTo_pt_focus bufPtr dqDec sPt.vec bIdx hb (by omega)
    let evalRest : SepProp :=
      ptsToUninit (rb0.sp - 720#64) 0x40 ∗
      ptsToU64 ((rb0.sp - 720#64) + 0x40#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
      ptsToUninit ((rb0.sp - 720#64) + 0x48#64) 0x10 ∗
      ptsToU64 ((rb0.sp - 720#64) + 0x68#64) .full pvBufPtr ∗
      ptsToU64 ((rb0.sp - 720#64) + 0x70#64) .full 16#64 ∗
      ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 0x60 ∗ PtRefSliceOwn pvBufPtr pvRefs ∗
      SortedSetSliceWithPtrs D.A.Block selfPtr dqDec dec.pts bps ∗ rest
    rw [hrb_7, hpt_foc]; clear hrb_7
    sym_steps
    rw [hx9_7]
    sym_branch hbr_ne294
    · -- Binary search MISS (`0x294`):
      have hmiss : ptB.x.value ≠ target.x.value := by
        intro heq; rw [show (sPt.vec[bIdx]'hb) = ptB from rfl, heq] at hbr_ne294
        simp at hbr_ne294
      simp only [hmiss, ↓reduceIte] at hbs_eq
      obtain ⟨eBs, heBs⟩ : ∃ eBs, sPt.binarySearch target = .error eBs := by
        rw [hbs_eq]; split <;> exact ⟨_, rfl⟩
      have hpoly_pl : poly < polys.length := by omega
      have hpoly_opt : polys[poly]? = some (polys[poly]'hpoly_pl) := List.getElem?_eq_getElem hpoly_pl
      have hpoly_getD : polys.getD poly none = polys[poly]'hpoly_pl := by
        rw [List.getD_eq_getElem?_getD, hpoly_opt]; rfl
      have hpl_foc294 := optPolySliceOwn_focus D.A.Block polys ((rb0.sp - 720#64) + 0x78#64) poly
        hpoly_pl (by rw [hpl16]; exact h78_bnd)
      rw [hpoly_getD] at hpl_foc294
      sym_steps to 0x298
      rw [umaddl24_eq ((rb0.sp - 720#64) + 0x78#64) hpoly16]
      have ha78 : ((rb0.sp - 720#64) + 0x78#64) + BitVec.ofNat 64 (poly * 24) =
          (rb0.sp - 720#64) + BitVec.ofNat 64 (120 + poly * 24) := bv_add_ofNat_add _ _ _
      rcases hp_cached : polys[poly]'hpoly_pl with _ | pCached
      · -- Cache MISS (`polys[poly] = none`, `0x2a4 .. 0x594`):
        rw [hp_cached] at hpl_foc294
        rw [hpl_foc294]
        refine with_optPolyOwn_none D.A.Block (((rb0.sp - 720#64) + 0x78#64) + BitVec.ofNat 64 (poly * 24))
          (by sep_cancel; exact Entails.rfl) fun hslot24 => ?_
        rw [ha78]; sym_steps to 0x2a4; rw [← ha78]
        have hpack_none :
            (ptsToU64 (((rb0.sp - 720#64) + 0x78#64) + BitVec.ofNat 64 (poly * 24)) .full vecNoneNicheWord ∗
              ptsToUninit ((((rb0.sp - 720#64) + 0x78#64) + BitVec.ofNat 64 (poly * 24)) + 8#64) 16) ⊢
            OptPolyOwn D.A.Block (((rb0.sp - 720#64) + 0x78#64) + BitVec.ofNat 64 (poly * 24)) none := by
          unfold OptPolyOwn; exact pure_sepConj_intro_left hslot24 Entails.rfl
        let pts := sPt.vec.take (dec.necessaryPoints poly)
        have hpts_len : pts.length = dec.necessaryPoints poly := List.length_take_of_le hnec_vec
        let interp := polyLagrangeInterpVal pts
        have hinterp_len : interp.coefficients.length = dec.necessaryPoints poly := by
          dsimp [interp]; rw [polyLagrangeInterpVal_length (by rw [hpts_len]; exact hnec1), hpts_len]
        have ⟨hk1, hcnt_set⟩ := countNone_set_some polys poly interp hpoly_pl hp_cached
        let physAfterI := physCur - interpPhysStep
        let slotsAfterI := slotsCur - interpSlotsStep
        have hsplit_take := ptsTo_pt_split_take bufPtr dqDec sPt.vec (dec.necessaryPoints poly)
          hnec_vec (by omega)
        have hpv_poly_lt : poly < pointsVecs.length := by omega
        have hpv_opt : pointsVecs[poly]? = some (pointsVecs[poly]'hpv_poly_lt) :=
          List.getElem?_eq_getElem hpv_poly_lt
        have hpv_eq_pts : pointsVecs[poly]'hpv_poly_lt = pts := by
          dsimp only [pts, sPt]; rw [← hpv_k, List.getD_eq_getElem?_getD, hpv_opt]; rfl
        have hinterp_ok := lagrangeInterpolate_eq_ok (pts := pts)
          (by rw [hpts_len]; exact hnec1) (by rw [hpts_len]; exact hnec_req1)
        have hset_opt : (polys.set poly (some interp))[poly]? = some (some interp) :=
          List.getElem?_set_self hpoly_pl
        have hset_getD : (polys.set poly (some interp)).getD poly none = some interp := by
          rw [List.getD_eq_getElem?_getD, hset_opt]; rfl
        have heval_pure := PolyEval.polyComputeAt_eq_ok interp target.x
        have hloop_step : dec.decodedMessageLoop pointsVecs (idx + 1) rem
            (polys.set poly (some interp))
            (out ++ u16ToBeBytes (polyComputeAtVal interp target.x).value) =
            .ok (polysFin, outFin) := by
          simp only [PolyDecoder.decodedMessageLoop] at hloop_eq
          rw [show idx % 16 = poly from rfl, hpts_get] at hloop_eq
          dsimp only at hloop_eq; rw [heBs] at hloop_eq; dsimp only at hloop_eq
          rw [hpoly_opt, hp_cached] at hloop_eq; dsimp only at hloop_eq
          rw [hpv_opt, hpv_eq_pts] at hloop_eq
          dsimp only [bind, Except.bind, pure, Except.pure] at hloop_eq
          rw [hinterp_ok] at hloop_eq; dsimp only [bind, Except.bind, pure, Except.pure] at hloop_eq
          rw [hset_opt] at hloop_eq; dsimp only [bind, Except.bind, pure, Except.pure] at hloop_eq
          rw [heval_pure] at hloop_eq; dsimp only [bind, Except.bind, pure, Except.pure] at hloop_eq
          exact hloop_eq
        have hpl_inv' : ∀ k < 16, ∀ p : Poly,
            (polys.set poly (some interp)).getD k none = some p →
            p.coefficients.length = dec.necessaryPoints k := by
          intro k hk p hp
          rw [List.getD_eq_getElem?_getD] at hp
          by_cases hkp : k = poly
          · subst hkp; rw [hset_opt] at hp; injection hp with hp_eq; subst hp_eq; exact hinterp_len
          · rw [List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD] at hp
            exact hpl_inv k hk p hp
        have hpn_need := heval_need_p poly hpoly16
        have hpc_cost := heval_cost_p poly hpoly16
        have hsc_cost := heval_cost_s poly hpoly16
        have hmul_ip : ((polys.filter Option.isNone).length - 1) * interpPhysStep + interpPhysStep =
            (polys.filter Option.isNone).length * interpPhysStep := by
          have hk_eq : (polys.filter Option.isNone).length =
              ((polys.filter Option.isNone).length - 1) + 1 := by omega
          conv => rhs; rw [hk_eq, Nat.add_mul, Nat.one_mul]
        have hmul_is : interpSlotsStep * ((polys.filter Option.isNone).length - 1) + interpSlotsStep =
            interpSlotsStep * (polys.filter Option.isNone).length := by
          have hk_eq : (polys.filter Option.isNone).length =
              ((polys.filter Option.isNone).length - 1) + 1 := by omega
          conv => rhs; rw [hk_eq, Nat.mul_succ]
        have hmul_ep : evalPhysStep * (rem + 1) = evalPhysStep * rem + evalPhysStep := Nat.mul_succ _ _
        have hmul_es : evalSlotsStep * (rem + 1) = evalSlotsStep * rem + evalSlotsStep := Nat.mul_succ _ _
        have ⟨h_more_k, h_done_k⟩ := h_next
          (polys.set poly (some interp))
          (out ++ u16ToBeBytes (polyComputeAtVal interp target.x).value)
          (physAfterI - polyComputeAtPhysCostGen D.A.allocPhys D.A.reallocPhys D.A.freeRefund interp.coefficients.length)
          (slotsAfterI - polyComputeAtSlotsCostGen D.A.allocSlots D.A.reallocSlots interp.coefficients.length)
          (by simp [hout_len, u16ToBeBytes]; omega)
          (by simp [hpl16]) hpl_inv' hloop_step
          (by rw [hcnt_set, hinterp_len]; dsimp only [physAfterI]; omega)
          (by rw [hcnt_set, hinterp_len]; dsimp only [slotsAfterI]; omega)
        let missRest : SepProp :=
          ptsTo (bufPtr + BitVec.ofNat 64 (dec.necessaryPoints poly * 4)) dqDec
            (ptListLeBytes (sPt.vec.drop (dec.necessaryPoints poly))) ∗
          ptsToU64 (selfPtr + BitVec.ofNat 64 (poly * 24)) dqDec (BitVec.ofNat 64 cap) ∗
          ptsToU64 (selfPtr + BitVec.ofNat 64 (poly * 24 + 8)) dqDec bufPtr ∗
          ptsToU64 (selfPtr + BitVec.ofNat 64 (poly * 24 + 16)) dqDec (BitVec.ofNat 64 sPt.vec.length) ∗
          (if dqDec = .full
           then ptsToUninit (bufPtr + BitVec.ofNat 64 (sPt.vec.length * 4))
             ((cap - sPt.vec.length) * 4) ∗ D.A.Block bufPtr (cap * 4)
           else Carbon.emp) ∗
          SortedSetSliceWithPtrs D.A.Block selfPtr dqDec (dec.pts.take poly) (bps.take poly) ∗
          SortedSetSliceWithPtrs D.A.Block (selfPtr + BitVec.ofNat 64 ((poly + 1) * 24)) dqDec
            (dec.pts.drop (poly + 1)) (bps.drop (poly + 1)) ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x1f8#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x200#64) .full outBufPtr ∗
          ptsToU64 ((rb0.sp - 720#64) + 0x208#64) .full (BitVec.ofNat 64 (2 * idx)) ∗
          ptsTo outBufPtr .full out ∗
          ptsToUninit (outBufPtr + BitVec.ofNat 64 (2 * idx)) (2 * (dec.ptsNeeded - idx)) ∗ rest
        have hls_init := congr (congrArg Prod.mk (rfl : selfPtr = selfPtr))
          (congr (congrArg Prod.mk (rfl : BitVec.ofNat 64 idx = BitVec.ofNat 64 idx)) hd8_7)
        refine reaches_frame_regs
          (by
            sep_rw [hpack_none, ← hpl_foc294, ← hpt_foc]
            rw [hsplit_take]; dsimp only [pts, missRest]; sep_perm)
          (interp_cache_miss_from_2a4 D { rb0 with x20 := selfPtr, x22 := BitVec.ofNat 64 idx } _
            pvBufPtr bufPtr dqDec poly dec.ptsNeeded
            pvRefs polys pts physCur slotsCur physAfterI slotsAfterI
            interpPhysStep interpSlotsStep stackRem prepSN compSN storageInv missRest postGoal
            hpl hcode (hprep_ok bufPtr pts) (fun wP k hk => hcomp_ok wP bufPtr pts k hk)
            hsp0_align hsp0_bnd hst_alloc hst_dealloc hst_prep hst_comp hpv_bnd
            hpoly16 hpvr16 hpl16
            (by rw [hpvr_eq poly hpoly16, hpts_len])
            (by rw [hpoly_getD, hp_cached])
            (by rw [hpts_len]; exact hnec1) (by rw [hpts_len]; exact hnec_max)
            (by rw [hpts_len]; exact hinterp_p poly hpoly16 hnec1)
            (by rw [hpts_len]; exact hinterp_s poly hpoly16 hnec1)
            (by dsimp [physAfterI]; omega)
            (by dsimp [slotsAfterI]; omega)
            rfl rfl rfl rfl hls_init
            (fun rb_594 h19_5 h24_5 h25_5 h26_5 h29_5 hsp_5 hls_5 => by
              refine reaches_frame_regs
                (by dsimp only [pts, missRest, evalRest]; sep_rw [← hsplit_take]; sep_rw [hrepack_ss]; sep_perm)
                (decoded_msg_eval_and_push_from_594 D.A rb0 rb_594 selfPtr outBufPtr idx dec.ptsNeeded
                  interp (polys.set poly (some interp)) out physAfterI slotsAfterI
                  stackRem evalSN storageInv evalRest postGoal
                  hpl hcode (fun cP => heval_ok cP interp target.x physAfterI slotsAfterI)
                  hsp0_align hsp0_bnd hst_eval (by omega) hreq_max hout_bnd hout_len
                  (by simp [hpl16]) h78_bnd hset_getD
                  hmax8 (by rw [hinterp_len]; exact hnec_req)
                  (by rw [hinterp_len]; dsimp [physAfterI]; omega)
                  (by rw [hinterp_len]; dsimp [slotsAfterI]; omega)
                  h19_5 (congrArg Prod.fst hls_5) (congrArg (Prod.fst ∘ Prod.snd) hls_5)
                  h24_5 h25_5 h26_5 h29_5 hsp_5 (congrArg (Prod.snd ∘ Prod.snd) hls_5)
                  (fun hi_more rb_n h20n h22n h23n h24n h25n h26n h29n hspn hd8n =>
                    reaches_frame_regs (by dsimp only [evalRest]; sep_perm)
                      (h_more_k hi_more rb_n h20n h22n h23n h24n h25n h26n h29n hspn hd8n))
                  (fun hi_end rb_e h29e hspe hd8e =>
                    reaches_frame_regs (by dsimp only [evalRest]; sep_perm)
                      (h_done_k hi_end rb_e h29e hspe hd8e)))))
      · -- Cache HIT (`polys[poly] = some pCached`, `0x294 .. 0x2a0 -> 0x594`):
        have hp_getD : polys.getD poly none = some pCached := by rw [hpoly_getD, hp_cached]
        have hp_len : pCached.coefficients.length = dec.necessaryPoints poly :=
          hpl_inv poly hpoly16 pCached hp_getD
        rw [hp_cached] at hpl_foc294
        rw [hpl_foc294]
        refine with_optPolyOwn_some D.A.Block
          (((rb0.sp - 720#64) + 0x78#64) + BitVec.ofNat 64 (poly * 24)) pCached
          (by sep_cancel; exact Entails.rfl) fun capP ptrP hpure_p => ?_
        have ⟨_, _, _, hcapP63, _, _, _, _⟩ := hpure_p
        have hcmn_p : BitVec.ofNat 64 capP + 1#64 ≠ 0#64 := by
          intro h0; have ht := congrArg BitVec.toNat h0
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
          change capP + 1 = 0 at ht; omega
        have hpack_some :
            (ptsToU64 (((rb0.sp - 720#64) + 0x78#64) + BitVec.ofNat 64 (poly * 24)) .full
                (BitVec.ofNat 64 capP) ∗
              ptsToU64 ((((rb0.sp - 720#64) + 0x78#64) + BitVec.ofNat 64 (poly * 24)) + 8#64) .full ptrP ∗
              ptsToU64 ((((rb0.sp - 720#64) + 0x78#64) + BitVec.ofNat 64 (poly * 24)) + 16#64) .full
                (BitVec.ofNat 64
                  ((LibsignalBinary.Proofs.Spqr.Defs.gf16ListLeBytes pCached.coefficients).length / 2)) ∗
              (if capP = 0 then Carbon.emp
               else ptsTo ptrP .full
                 (LibsignalBinary.Proofs.Spqr.Defs.gf16ListLeBytes pCached.coefficients) ∗
                 ptsToUninit
                   (ptrP + BitVec.ofNat 64
                     ((LibsignalBinary.Proofs.Spqr.Defs.gf16ListLeBytes pCached.coefficients).length / 2 * 2))
                   ((capP - (LibsignalBinary.Proofs.Spqr.Defs.gf16ListLeBytes pCached.coefficients).length / 2) * 2) ∗
                 D.A.Block ptrP (capP * 2))) ⊢
            OptPolyOwn D.A.Block (((rb0.sp - 720#64) + 0x78#64) + BitVec.ofNat 64 (poly * 24))
              (some pCached) := by
          unfold OptPolyOwn PolyOwn SpqrFlatVecOwn
          refine Entails.trans ?_ (sepExists_intro _ capP)
          refine Entails.trans ?_ (sepExists_intro _ ptrP)
          simp only [↓reduceIte]
          exact pure_sepConj_intro_left hpure_p (by sep_perm)
        have heval_pure := PolyEval.polyComputeAt_eq_ok pCached target.x
        have hloop_step : dec.decodedMessageLoop pointsVecs (idx + 1) rem polys
            (out ++ u16ToBeBytes (polyComputeAtVal pCached target.x).value) =
            .ok (polysFin, outFin) := by
          simp only [PolyDecoder.decodedMessageLoop] at hloop_eq
          rw [show idx % 16 = poly from rfl, hpts_get] at hloop_eq
          dsimp only at hloop_eq; rw [heBs] at hloop_eq; dsimp only at hloop_eq
          rw [hpoly_opt, hp_cached] at hloop_eq
          dsimp only [bind, Except.bind, pure, Except.pure] at hloop_eq
          rw [hpoly_opt, hp_cached] at hloop_eq
          dsimp only [bind, Except.bind, pure, Except.pure] at hloop_eq
          rw [heval_pure] at hloop_eq; dsimp only [bind, Except.bind, pure, Except.pure] at hloop_eq
          exact hloop_eq
        have hpn_need := heval_need_p poly hpoly16
        have hpc_cost := heval_cost_p poly hpoly16
        have hsc_cost := heval_cost_s poly hpoly16
        have hmul_ep : evalPhysStep * (rem + 1) = evalPhysStep * rem + evalPhysStep := Nat.mul_succ _ _
        have hmul_es : evalSlotsStep * (rem + 1) = evalSlotsStep * rem + evalSlotsStep := Nat.mul_succ _ _
        have ⟨h_more_k, h_done_k⟩ := h_next polys
          (out ++ u16ToBeBytes (polyComputeAtVal pCached target.x).value)
          (physCur - polyComputeAtPhysCostGen D.A.allocPhys D.A.reallocPhys D.A.freeRefund pCached.coefficients.length)
          (slotsCur - polyComputeAtSlotsCostGen D.A.allocSlots D.A.reallocSlots pCached.coefficients.length)
          (by simp [hout_len, u16ToBeBytes]; omega) hpl16 hpl_inv hloop_step
          (by rw [hp_len]; omega) (by rw [hp_len]; omega)
        rw [ha78]; sym_steps; sym_branch hbr_ne594
        · rw [← ha78]
          refine reaches_frame_regs
            (by sep_rw [hpack_some, ← hpl_foc294, ← hpt_foc]; sep_rw [hrepack_ss]; dsimp only [evalRest]; sep_perm)
            (decoded_msg_eval_and_push_from_594 D.A rb0 _ selfPtr outBufPtr idx dec.ptsNeeded
              pCached polys out physCur slotsCur stackRem evalSN storageInv evalRest postGoal
              hpl hcode (fun cP => heval_ok cP pCached target.x physCur slotsCur)
              hsp0_align hsp0_bnd hst_eval (by omega) hreq_max hout_bnd hout_len
              hpl16 h78_bnd hp_getD hmax8 (by rw [hp_len]; exact hnec_req)
              (by rw [hp_len]; omega) (by rw [hp_len]; omega)
              rfl rfl rfl rfl rfl rfl rfl rfl hd8_7
              (fun hi_more rb_n h20n h22n h23n h24n h25n h26n h29n hspn hd8n =>
                reaches_frame_regs (by dsimp only [evalRest]; sep_perm)
                  (h_more_k hi_more rb_n h20n h22n h23n h24n h25n h26n h29n hspn hd8n))
              (fun hi_end rb_e h29e hspe hd8e =>
                reaches_frame_regs (by dsimp only [evalRest]; sep_perm)
                  (h_done_k hi_end rb_e h29e hspe hd8e)))
        · exact False.elim (hcmn_p (by simpa using hbr_ne594))
    · -- Binary search HIT (`0x27c .. 0x290 -> 0x5c0`):
      have hhit : ptB.x.value = target.x.value := by
        have hb_eq : BitVec.zeroExtend 32 ptB.x.value = BitVec.zeroExtend 32 target.x.value := by
          simpa using hbr_ne294
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        have hbit := congrArg (fun v => v.getLsbD k) hb_eq
        simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth,
          decide_eq_true (by omega : k < 32), Bool.true_and] at hbit
        exact hbit
      simp only [hhit, ↓reduceIte] at hbs_eq
      have hvec_b : sPt.vec[bIdx]? = some ptB := List.getElem?_eq_getElem hb
      have hloop_step : dec.decodedMessageLoop pointsVecs (idx + 1) rem polys
          (out ++ u16ToBeBytes ptB.y.value) = .ok (polysFin, outFin) := by
        simp only [PolyDecoder.decodedMessageLoop] at hloop_eq
        rw [show idx % 16 = poly from rfl, hpts_get] at hloop_eq
        dsimp only at hloop_eq; rw [hbs_eq] at hloop_eq; dsimp only at hloop_eq
        rw [hvec_b] at hloop_eq; dsimp only [bind, Except.bind, pure, Except.pure] at hloop_eq
        exact hloop_eq
      have hmul_ep : evalPhysStep * (rem + 1) = evalPhysStep * rem + evalPhysStep := Nat.mul_succ _ _
      have hmul_es : evalSlotsStep * (rem + 1) = evalSlotsStep * rem + evalSlotsStep := Nat.mul_succ _ _
      have ⟨h_more_k, h_done_k⟩ := h_next polys (out ++ u16ToBeBytes ptB.y.value)
        physCur slotsCur (by simp [hout_len, u16ToBeBytes]; omega) hpl16 hpl_inv hloop_step
        (by omega) (by omega)
      have hne_cap : BitVec.ofNat 64 (2 * idx) ≠ BitVec.ofNat 64 (2 * dec.ptsNeeded) := by
        intro h; have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at ht; omega
      sym_steps; sym_branch hbr_eq5b8
      · exact False.elim (hne_cap (by simpa using hbr_eq5b8))
      · sym_steps to 0x5c0
        let hitRest : SepProp :=
          StackBelow (rb0.sp - 720#64) stackRem ∗
          OptPolySliceOwn D.A.Block ((rb0.sp - 720#64) + 0x78#64) polys ∗
          storageInv ∗ D.A.Heap physCur slotsCur ∗ evalRest
        refine reaches_frame_regs
          (by sep_rw [← hpt_foc]; sep_rw [hrepack_ss]; dsimp only [hitRest, evalRest]; sep_perm)
          (decoded_msg_push_be_from_5c0 rb0 _ selfPtr outBufPtr idx dec.ptsNeeded
            ptB.y.value out hitRest postGoal hcode hsp0_align hsp0_bnd (by omega) hreq_max hout_bnd hout_len
            (lsr8_ubfm_u16_trunc8 ptB.y.value) rfl (zext64_u16_trunc8 ptB.y.value)
            rfl rfl rfl rfl rfl rfl rfl hd8_7
            (fun hi_more rb_n h20n h22n h23n h24n h25n h26n h29n hspn hd8n =>
              reaches_frame_regs (by dsimp only [hitRest, evalRest]; sep_perm)
                (h_more_k hi_more rb_n h20n h22n h23n h24n h25n h26n h29n hspn hd8n))
            (fun hi_end rb_e h29e hspe hd8e =>
              reaches_frame_regs (by dsimp only [hitRest, evalRest]; sep_perm)
                (h_done_k hi_end rb_e h29e hspe hd8e)))
  sym_steps to 0x228
  rw [hands_poly]
  sym_steps to 0x22c
  rw [umaddl24_eq selfPtr hpoly16]
  sym_steps; sym_branch hbr_cbz230
  · exact False.elim (hvec_ne0 (by simpa using hbr_cbz230))
  · sym_steps; sym_branch hbr_eq270
    · have hv_eq1 : sPt.vec.length = 1 := by
        have hb1 : BitVec.ofNat 64 sPt.vec.length = 1#64 := by simpa using hbr_eq270
        have ht := congrArg BitVec.toNat hb1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
      have hbIdx0 : bIdx = 0 := by dsimp [bIdx]; rw [hv_eq1]; unfold hwBisectLoop; simp
      refine reaches_frame_regs (by sep_perm)
        (hfinish_270 _ rfl
          (by rw [hbIdx0]; exact (BitVec.add_zero bufPtr).symm)
          (lsr4_ubfm_trunc16 idx)
          rfl rfl rfl rfl rfl rfl rfl rfl hd8)
    · have hv_gt1 : 1 < sPt.vec.length := by
        have hne1 : BitVec.ofNat 64 sPt.vec.length ≠ 1#64 := by simpa using hbr_eq270
        by_contra hle1
        exact hne1 (by rw [show sPt.vec.length = 1 by omega])
      sym_steps to 0x248
      let bisectRest : SepProp :=
        ptsToU64 (selfPtr + BitVec.ofNat 64 (poly * 24)) dqDec (BitVec.ofNat 64 cap) ∗
        ptsToU64 (selfPtr + BitVec.ofNat 64 (poly * 24 + 8)) dqDec bufPtr ∗
        ptsToU64 (selfPtr + BitVec.ofNat 64 (poly * 24 + 16)) dqDec (BitVec.ofNat 64 sPt.vec.length) ∗
        (if dqDec = .full
         then ptsToUninit (bufPtr + BitVec.ofNat 64 (sPt.vec.length * 4))
           ((cap - sPt.vec.length) * 4) ∗ D.A.Block bufPtr (cap * 4)
         else Carbon.emp) ∗
        SortedSetSliceWithPtrs D.A.Block selfPtr dqDec (dec.pts.take poly) (bps.take poly) ∗
        SortedSetSliceWithPtrs D.A.Block (selfPtr + BitVec.ofNat 64 ((poly + 1) * 24)) dqDec
          (dec.pts.drop (poly + 1)) (bps.drop (poly + 1)) ∗
        StackBelow (rb0.sp - 720#64) stackRem ∗
        ptsToUninit (rb0.sp - 720#64) 0x40 ∗
        ptsToU64 ((rb0.sp - 720#64) + 0x40#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToUninit ((rb0.sp - 720#64) + 0x48#64) 0x10 ∗
        ptsToU64 ((rb0.sp - 720#64) + 0x68#64) .full pvBufPtr ∗
        ptsToU64 ((rb0.sp - 720#64) + 0x70#64) .full 16#64 ∗
        OptPolySliceOwn D.A.Block ((rb0.sp - 720#64) + 0x78#64) polys ∗
        ptsToU64 ((rb0.sp - 720#64) + 0x1f8#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
        ptsToU64 ((rb0.sp - 720#64) + 0x200#64) .full outBufPtr ∗
        ptsToU64 ((rb0.sp - 720#64) + 0x208#64) .full (BitVec.ofNat 64 (2 * idx)) ∗
        ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 0x60 ∗
        ptsTo outBufPtr .full out ∗
        ptsToUninit (outBufPtr + BitVec.ofNat 64 (2 * idx)) (2 * (dec.ptsNeeded - idx)) ∗
        PtRefSliceOwn pvBufPtr pvRefs ∗ storageInv ∗ D.A.Heap physCur slotsCur ∗ rest
      refine reaches_frame_regs (by dsimp only [bisectRest]; sep_perm)
        (decoded_msg_bisect_loop rb0 bufPtr dqDec sPt.vec target.x.value bisectRest postGoal
          hcode (by omega) sPt.vec.length 0 _ hv_gt1 (Nat.zero_add _ ▸ Nat.le_refl _)
          rfl (lsr4_ubfm_trunc16 idx) rfl rfl hd8
          (fun rb_6c hx0_6 hx8_6 hx9_6 hx11_6 _ h20_6 _ h22_6 h23_6 h24_6 h25_6 h26_6 h29_6 hsp_6 hd8_6 => by
            have hrb_6 : rb_6c = { rb_6c with
                x8 := bufPtr, x11 := BitVec.ofNat 64 bIdx } := by
              clear hd8_6 hx9_6
              cases rb_6c; dsimp only at hx8_6 hx11_6; subst hx8_6 hx11_6; rfl
            rw [hrb_6]; sym_steps to 0x270
            rw [lsl2_bIdx_eq (by omega)]
            refine reaches_frame_regs (by dsimp only [bisectRest]; sep_perm)
              (hfinish_270 _ hx0_6 rfl (by rw [hx9_6]; exact lsr4_ubfm_trunc16 idx)
                h20_6 h22_6 h23_6 h24_6 h25_6 h26_6 h29_6 hsp_6 hd8_6)))

/-- Full `0 .. ptsNeeded` message reconstruction loop (`0x224 .. 0x608`). -/
theorem decoded_msg_main_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (D : SpqrDecodedMsgDeps onExit pl ctx)
    (rb0 : MachineRegs) (selfPtr pvBufPtr outBufPtr : BitVec 64)
    (dqDec : Dfrac) (dec : PolyDecoder) (bps : List (BitVec 64))
    (pvRefs : List (BitVec 64 × Nat)) (pointsVecs : List (List Pt))
    (polysFin : List (Option Poly)) (outFin : List (BitVec 8))
    (physFloor slotsFloor
      interpPhysStep interpSlotsStep evalPhysPeak evalPhysStep evalSlotsStep
      stackRem prepSN compSN evalSN : Nat)
    (storageInv rest : SepProp) (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hprep_ok : ∀ ptsPtr pts pa sa,
      AbiCallOk onExit (pl.atomAddr polyLagrangePrepAtom.id) ctx
        (prepRawAbiSpec D.A ((rb0.sp - 720#64) + 0x240#64) ptsPtr dqDec pts pa sa prepSN storageInv))
    (hcomp_ok : ∀ workPtr ptsPtr pts k, k < pts.length →
      AbiCallOk onExit (pl.atomAddr polyLagrangeCompAtom.id) ctx
        (compStepAbiSpec workPtr ptsPtr dqDec pts k compSN storageInv))
    (heval_ok : ∀ coeffsPtr p x pa sa,
      AbiCallOk onExit (pl.atomAddr polyComputeAtAtom.id) ctx
        (evalStepAbiSpec D.A coeffsPtr p x pa sa evalSN storageInv))
    (hsp0_align : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 720 ≤ rb0.sp.toNat)
    (hself_bnd : selfPtr.toNat + 0x190 ≤ 2 ^ 64)
    (hpv_bnd : pvBufPtr.toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outBufPtr.toNat + 2 * dec.ptsNeeded ≤ 2 ^ 64)
    (hst_alloc : D.A.allocStackNeed ≤ stackRem) (hst_dealloc : D.A.freeStackNeed ≤ stackRem)
    (hst_prep : prepSN ≤ stackRem) (hst_comp : compSN ≤ stackRem) (hst_eval : evalSN ≤ stackRem)
    (h16 : dec.pts.length = 16) (hwf : PolyDecoderWf dec)
    (hmax8 : 8 ≤ D.A.maxReq) (hreq : 2 * dec.ptsNeeded ≤ D.A.maxReq)
    (hmax_nec : ∀ k < 16, 2 * (dec.necessaryPoints k + 1) ≤ D.A.maxReq)
    (hinterp_p : ∀ k < 16, 1 ≤ dec.necessaryPoints k →
      D.A.allocPhys (2 * dec.necessaryPoints k) + D.A.allocPhys (2 * (dec.necessaryPoints k + 1)) +
        D.A.allocPhys (2 * (dec.necessaryPoints k + 1)) ≤ interpPhysStep)
    (hinterp_s : ∀ k < 16, 1 ≤ dec.necessaryPoints k →
      D.A.allocSlots (2 * dec.necessaryPoints k) + D.A.allocSlots (2 * (dec.necessaryPoints k + 1)) +
        D.A.allocSlots (2 * (dec.necessaryPoints k + 1)) ≤ interpSlotsStep)
    (heval_need_p : ∀ k < 16,
      polyComputeAtPhysNeedGen D.A.allocPhys D.A.reallocPhys (dec.necessaryPoints k) ≤
        evalPhysPeak + evalPhysStep)
    (heval_cost_p : ∀ k < 16,
      polyComputeAtPhysCostGen D.A.allocPhys D.A.reallocPhys D.A.freeRefund (dec.necessaryPoints k) ≤
        evalPhysStep)
    (heval_cost_s : ∀ k < 16,
      polyComputeAtSlotsCostGen D.A.allocSlots D.A.reallocSlots (dec.necessaryPoints k) ≤
        evalSlotsStep)
    (hbp16 : bps.length = 16) (hpvr16 : pvRefs.length = 16) (hpv16 : pointsVecs.length = 16)
    (hpvr_eq : ∀ k < 16, pvRefs.getD k (0#64, 0) = (bps.getD k 0#64, dec.necessaryPoints k))
    (hpv_eq : ∀ k < 16,
      pointsVecs.getD k [] = (dec.pts.getD k SortedSetPt.new).vec.take (dec.necessaryPoints k) ∧
      dec.necessaryPoints k ≤ (dec.pts.getD k SortedSetPt.new).vec.length)
    (h_exit608 : ∀ (physEnd slotsEnd : Nat) (rb_end : MachineRegs),
      physFloor ≤ physEnd → slotsFloor ≤ slotsEnd →
      polysFin.length = 16 → outFin.length = 2 * dec.ptsNeeded →
      rb_end.x29 = rb0.sp - 96#64 → rb_end.sp = rb0.sp - 720#64 → d8To15 rb_end = d8To15 rb0 →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x608)
        (ctx ∗ regsOwn rb_end ∗
          (StackBelow (rb0.sp - 720#64) stackRem ∗ ptsToUninit (rb0.sp - 720#64) 0x40 ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x40#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
            ptsToUninit ((rb0.sp - 720#64) + 0x48#64) 0x10 ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x68#64) .full pvBufPtr ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x70#64) .full 16#64 ∗
            OptPolySliceOwn D.A.Block ((rb0.sp - 720#64) + 0x78#64) polysFin ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x1f8#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x200#64) .full outBufPtr ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x208#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
            ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 0x60 ∗ ptsTo outBufPtr .full outFin ∗
            PtRefSliceOwn pvBufPtr pvRefs ∗ SortedSetSliceWithPtrs D.A.Block selfPtr dqDec dec.pts bps ∗
            storageInv ∗ D.A.Heap physEnd slotsEnd ∗ rest)) postGoal) :
    ∀ (rem idx : Nat) (polys : List (Option Poly)) (out : List (BitVec 8))
      (physCur slotsCur : Nat) (rb_cur : MachineRegs),
      idx + (rem + 1) = dec.ptsNeeded → out.length = 2 * idx → polys.length = 16 →
      (∀ k < 16, ∀ p : Poly, polys.getD k none = some p → p.coefficients.length = dec.necessaryPoints k) →
      dec.decodedMessageLoop pointsVecs idx (rem + 1) polys out = .ok (polysFin, outFin) →
      physFloor + (polys.filter Option.isNone).length * interpPhysStep +
        evalPhysPeak + evalPhysStep * (rem + 1) ≤ physCur →
      slotsFloor + interpSlotsStep * (polys.filter Option.isNone).length +
        evalSlotsStep * (rem + 1) ≤ slotsCur →
      rb_cur.x20 = selfPtr → rb_cur.x22 = BitVec.ofNat 64 idx →
      rb_cur.x23 = BitVec.ofNat 64 (2 * idx) → rb_cur.x24 = BitVec.ofNat 64 dec.ptsNeeded →
      rb_cur.x25 = 24#64 → rb_cur.x26 = (rb0.sp - 720#64) + 0x78#64 →
      rb_cur.x29 = rb0.sp - 96#64 → rb_cur.sp = rb0.sp - 720#64 → d8To15 rb_cur = d8To15 rb0 →
      Reaches onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id + BitVec.ofNat 64 0x224)
        (ctx ∗ regsOwn rb_cur ∗
          (StackBelow (rb0.sp - 720#64) stackRem ∗ ptsToUninit (rb0.sp - 720#64) 0x40 ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x40#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
            ptsToUninit ((rb0.sp - 720#64) + 0x48#64) 0x10 ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x68#64) .full pvBufPtr ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x70#64) .full 16#64 ∗
            OptPolySliceOwn D.A.Block ((rb0.sp - 720#64) + 0x78#64) polys ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x1f8#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x200#64) .full outBufPtr ∗
            ptsToU64 ((rb0.sp - 720#64) + 0x208#64) .full (BitVec.ofNat 64 (2 * idx)) ∗
            ptsToUninit ((rb0.sp - 720#64) + 0x210#64) 0x60 ∗ ptsTo outBufPtr .full out ∗
            ptsToUninit (outBufPtr + BitVec.ofNat 64 (2 * idx)) (2 * (dec.ptsNeeded - idx)) ∗
            PtRefSliceOwn pvBufPtr pvRefs ∗ SortedSetSliceWithPtrs D.A.Block selfPtr dqDec dec.pts bps ∗
            storageInv ∗ D.A.Heap physCur slotsCur ∗ rest)) postGoal := by
  intro rem
  induction rem with
  | zero =>
    intro idx polys out physCur slotsCur rb_cur hsum hout_len hpl16 hpl_inv hloop_eq hphys hslots hx20 hx22 hx23 hx24 hx25 hx26 hx29 hsp hd8
    refine decoded_msg_iter_from_224 D rb0 rb_cur selfPtr pvBufPtr outBufPtr dqDec dec bps pvRefs pointsVecs
      0 idx polys polysFin out outFin physCur slotsCur physFloor slotsFloor
      interpPhysStep interpSlotsStep evalPhysPeak evalPhysStep evalSlotsStep
      stackRem prepSN compSN evalSN storageInv rest postGoal
      hpl hcode hprep_ok hcomp_ok heval_ok hsp0_align hsp0_bnd hself_bnd hpv_bnd hout_bnd
      hst_alloc hst_dealloc hst_prep hst_comp hst_eval h16 hwf hmax8 hreq hmax_nec
      hinterp_p hinterp_s heval_need_p heval_cost_p heval_cost_s
      hbp16 hpvr16 hpv16 hpvr_eq hpv_eq
      hsum hout_len hpl16 hpl_inv hloop_eq hphys hslots hx20 hx22 hx23 hx24 hx25 hx26 hx29 hsp hd8
      (fun polys' out' physN slotsN hout' hpl' _ hloop0 hpN hsN => ⟨fun hlt => by omega, ?_⟩)
    intro hi_end rb_e h29e hspe hd8e
    simp only [PolyDecoder.decodedMessageLoop, Except.ok.injEq, Prod.mk.injEq] at hloop0
    rcases hloop0 with ⟨rfl, rfl⟩
    rw [hi_end] at hout' ⊢
    exact h_exit608 physN slotsN rb_e (by omega) (by omega) hpl' hout' h29e hspe hd8e
  | succ rem' ih =>
    intro idx polys out physCur slotsCur rb_cur hsum hout_len hpl16 hpl_inv hloop_eq hphys hslots hx20 hx22 hx23 hx24 hx25 hx26 hx29 hsp hd8
    refine decoded_msg_iter_from_224 D rb0 rb_cur selfPtr pvBufPtr outBufPtr dqDec dec bps pvRefs pointsVecs
      (rem' + 1) idx polys polysFin out outFin physCur slotsCur physFloor slotsFloor
      interpPhysStep interpSlotsStep evalPhysPeak evalPhysStep evalSlotsStep
      stackRem prepSN compSN evalSN storageInv rest postGoal
      hpl hcode hprep_ok hcomp_ok heval_ok hsp0_align hsp0_bnd hself_bnd hpv_bnd hout_bnd
      hst_alloc hst_dealloc hst_prep hst_comp hst_eval h16 hwf hmax8 hreq hmax_nec
      hinterp_p hinterp_s heval_need_p heval_cost_p heval_cost_s
      hbp16 hpvr16 hpv16 hpvr_eq hpv_eq
      hsum hout_len hpl16 hpl_inv hloop_eq hphys hslots hx20 hx22 hx23 hx24 hx25 hx26 hx29 hsp hd8
      (fun polys' out' physN slotsN hout' hpl' hinv' hloop' hpN hsN =>
        ⟨fun _ rb_n h20n h22n h23n h24n h25n h26n h29n hspn hd8n =>
          ih (idx + 1) polys' out' physN slotsN rb_n (by omega) hout' hpl' hinv' hloop' hpN hsN
            h20n h22n h23n h24n h25n h26n h29n hspn hd8n,
         fun hend => by omega⟩)

end LibsignalBinary.Proofs.Spqr.PolyDecodedMsgLoop
