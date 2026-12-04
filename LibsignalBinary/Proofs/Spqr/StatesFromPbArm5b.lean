/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm5a
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 5b: Drop Loops & `PolyDecoder::from_pb` (`StatesFromPbArm5b`)

Proves `ptsTo`/stack combinators, nested `Vec<Vec<u8>>` error drop (`0x1898..0x18dc`), `0x0564`
`uc` deallocation, and the `0x174c..0x177c` `PolyDecoder::from_pb` call seam for Arm `5`
in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm5b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU8
  ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ptsTo_append ptsTo_nil
  ptsTo_uninit_of_full emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_trans bupd_frame_l bupd_frame_r ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Error ProtoAuthenticator PolynomialDecoder PolyDecoder
  PolynomialError V1State States StatesResult spqrPolyApi spqrAuthApi pbToProtoPolyDecoder
  HEADER_SIZE AUTHENTICATOR_MACSIZE decoderFromPbStateDecode)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (polyDecoderFromPb_isOk)
open LibsignalBinary.Proofs.Spqr.StatesDefs (PolyDecoderFromPbOutOwn polyErrTagByte
  polyDecoderFromPbCallSpec_frameX16 polyDecoderFromPbCallSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbPlacement
  SpqrStatesFromPbDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_ok forget_vec_hdr24 add_ofNat_bound ofNat64_ne_nicheMinus1 ofNat64_eq_iff_of_lt)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (pure_sepConj_eq_exists reaches_bupd_in
  reaches_rw_in reaches_merge_uninit_in forget_u64 reclaim_ite_buf cbz_zero_of_lt cbz_ne_zero
  cmn_minus1_beq_iff open_dropVecSlot_in jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed CsStatesFrame StatesCalleeSavedSlots StatesPostGoal SpqrErrWitness
  csStatesFrame_step csStatesFrame_call csStatesFrame_after_call spqrErrWitness_msgDecode
  mul24_shift_eq byteVecSlice_cons_to_dropSlot)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (unpack_polyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryBounds ClonedVecBuf)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm5a (u64_pair32_eq u64_u8_pad7_eq
  arm5_err_18e0 arm5_err_28d4 arm5_ok_1780)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  polyDecoderFromPbCallSpec_frameX16 polyDecoderFromPbCallSpec_frameX30

section Arm5b
variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}

/-! ## 1. Call, `ptsTo` Unpacking, & `pbPtr` / Stack Cleanup Combinators -/

omit [SepPersistent ctx] in
theorem cs_call_d8 {pc : BitVec 64} {rb : MachineRegs} {P : SepProp}
    {post : BitVec 64 → SepProp} {rb0 rb_prev rb_pre : MachineRegs} {d8Val : BitVec 64}
    (h : CsStatesFrame rb0 rb_prev) (hd8 : rb_prev.simd.v8.truncate 64 = d8Val)
    (hcs : CalleeSavedPreserved rb_pre rb)
    (hk : CsStatesFrame rb0 rb → rb.simd.v8.truncate 64 = d8Val → Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post)
    (hp8 : rb_pre.simd.v8.truncate 64 = rb_prev.simd.v8.truncate 64 := by rfl)
    (hp9 : rb_pre.simd.v9.truncate 64 = rb_prev.simd.v9.truncate 64 := by rfl)
    (hp10 : rb_pre.simd.v10.truncate 64 = rb_prev.simd.v10.truncate 64 := by rfl)
    (hp11 : rb_pre.simd.v11.truncate 64 = rb_prev.simd.v11.truncate 64 := by rfl)
    (hp12 : rb_pre.simd.v12.truncate 64 = rb_prev.simd.v12.truncate 64 := by rfl)
    (hp13 : rb_pre.simd.v13.truncate 64 = rb_prev.simd.v13.truncate 64 := by rfl)
    (hp14 : rb_pre.simd.v14.truncate 64 = rb_prev.simd.v14.truncate 64 := by rfl)
    (hp15 : rb_pre.simd.v15.truncate 64 = rb_prev.simd.v15.truncate 64 := by rfl) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  hk (csStatesFrame_call h hcs hp9 hp10 hp11 hp12 hp13 hp14 hp15) (hcs.d8_eq.trans (hp8.trans hd8))

omit [SepPersistent ctx] in
theorem open_alloc_post_in {pc : BitVec 64} {rbAl : MachineRegs} {P R : SepProp}
    {post : BitVec 64 → SepProp} (req physAvail slotsAvail : Nat)
    (hperm : P ⊢ (⌜rbAl.x0 ≠ 0#64 ∧ rbAl.x0.toNat % 16 = 0 ∧ rbAl.x0.toNat + req ≤ USER_VA_LIMIT ∧
        rbAl.x0.toNat + req ≤ 2 ^ 64⌝ ∗ ptsToUninit rbAl.x0 req ∗ m.Block rbAl.x0 req ∗
        m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)) ∗ R)
    (hk : ∀ dst : BitVec 64, dst = rbAl.x0 → dst ≠ 0#64 → dst.toNat + req ≤ 2 ^ 64 →
      Reaches onExit pc (ctx ∗ regsOwn rbAl ∗ (ptsToUninit dst req ∗ m.Block dst req ∗
        m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rbAl ∗ P) post := by
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rbAl) hperm)) ?_
  simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  exact Reaches.exists_left fun ⟨hne, _, _, hbnd⟩ => hk rbAl.x0 rfl hne hbnd

private theorem ptsTo_split8 {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n + 8) (h64 : 8 + n ≤ 2 ^ 64 := by decide) :
    ptsTo addr .full bs = (ptsToU64 addr .full (word64OfBytesLE bs 0) ∗ ptsTo (addr + 8#64) .full (bs.drop 8)) := by
  have hle : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := by
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
  conv_lhs => rw [← List.take_append_drop 8 bs]
  rw [ptsTo_append (by simp [List.length_take, List.length_drop, hlen]; exact h64),
    show (bs.take 8).length = 8 by simp [List.length_take, hlen], ← hle]; rfl

omit [SepPersistent ctx] in
theorem open_4u64_in {pc : BitVec 64} {rb : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 32) (hperm : P ⊢ ptsTo addr .full bs ∗ R)
    (hk : ∀ w0 w1 w2 w3 : BitVec 64, Reaches onExit pc (ctx ∗ regsOwn rb ∗
      (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1 ∗ ptsToU64 (addr + 16#64) .full w2 ∗
        ptsToU64 (addr + 24#64) .full w3) ∗ R) post) : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  have heq : ptsTo addr .full bs = (ptsToU64 addr .full (word64OfBytesLE bs 0) ∗
      ptsToU64 (addr + 8#64) .full (word64OfBytesLE (bs.drop 8) 0) ∗
      ptsToU64 (addr + 16#64) .full (word64OfBytesLE ((bs.drop 8).drop 8) 0) ∗
      ptsToU64 (addr + 24#64) .full (word64OfBytesLE (((bs.drop 8).drop 8).drop 8) 0)) := by
    rw [ptsTo_split8 (n := 24) hlen, ptsTo_split8 (n := 16) (by simp [List.length_drop, hlen]),
      ptsTo_split8 (n := 8) (by simp [List.length_drop, hlen]),
      ptsTo_split8 (n := 0) (by simp [List.length_drop, hlen]),
      List.eq_nil_of_length_eq_zero (l := ((((bs.drop 8).drop 8).drop 8).drop 8)) (by simp [List.length_drop, hlen]),
      ptsTo_nil]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm
  exact reaches_rw_in (Entails.of_eq heq) hperm (hk _ _ _ _)

omit [SepPersistent ctx] in
theorem open_5u64_in {pc : BitVec 64} {rb : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 40) (hperm : P ⊢ ptsTo addr .full bs ∗ R)
    (hk : ∀ w0 w1 w2 w3 w4 : BitVec 64, Reaches onExit pc (ctx ∗ regsOwn rb ∗
      (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1 ∗ ptsToU64 (addr + 16#64) .full w2 ∗
        ptsToU64 (addr + 24#64) .full w3 ∗ ptsToU64 (addr + 32#64) .full w4) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  refine reaches_rw_in (Entails.of_eq (ptsTo_split8 (n := 32) hlen)) hperm ?_
  refine open_4u64_in (addr + 8#64) (bs.drop 8) (by simp [List.length_drop, hlen])
    (by sep_frame; exact Entails.rfl) fun w1 w2 w3 w4 => ?_
  exact jump_join (hk (word64OfBytesLE bs 0) w1 w2 w3 w4)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm)

omit [SepPersistent ctx] in
theorem open_6u64_in {pc : BitVec 64} {rb : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 48) (hperm : P ⊢ ptsTo addr .full bs ∗ R)
    (hk : ∀ w0 w1 w2 w3 w4 w5 : BitVec 64, Reaches onExit pc (ctx ∗ regsOwn rb ∗
      (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1 ∗ ptsToU64 (addr + 16#64) .full w2 ∗
        ptsToU64 (addr + 24#64) .full w3 ∗ ptsToU64 (addr + 32#64) .full w4 ∗
        ptsToU64 (addr + 40#64) .full w5) ∗ R) post) : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  refine reaches_rw_in (Entails.of_eq (ptsTo_split8 (n := 40) hlen)) hperm ?_
  refine open_5u64_in (addr + 8#64) (bs.drop 8) (by simp [List.length_drop, hlen])
    (by sep_frame; exact Entails.rfl) fun w1 w2 w3 w4 w5 => ?_
  exact jump_join (hk (word64OfBytesLE bs 0) w1 w2 w3 w4 w5)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm)

private theorem bupd_join_u64 (base : BitVec 64) {Q : SepProp} (o n m : Nat) (w : BitVec 64)
    (hq : Q ⊢ |==> ptsToUninit (base + BitVec.ofNat 64 (o + 8)) n)
    (hm : 8 + n = m := by decide) (h64 : m ≤ 2 ^ 64 := by decide) :
    (ptsToU64 (base + BitVec.ofNat 64 o) .full w ∗ Q) ⊢ |==> ptsToUninit (base + BitVec.ofNat 64 o) m := by
  subst hm
  have h2 : (base + BitVec.ofNat 64 o) + 8#64 = base + BitVec.ofNat 64 (o + 8) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [← h2] at hq
  exact Entails.trans (sepConj_mono (forget_u64 _ w) hq) (Entails.trans (bupd_frame_r _ _)
    (Entails.trans (bupd_mono (bupd_frame_l _ _))
      (Entails.trans (Entails.of_eq (bupd_trans _)) (bupd_mono (Entails.of_eq (ptsToUninit_add h64).symm)))))

omit [SepPersistent ctx] in
theorem forget_pb12 {pc : BitVec 64} {rb : MachineRegs} {P R : SepProp}
    {post : BitVec 64 → SepProp} (pbPtr : BitVec 64)
    (w08 w10 w18 w20 w28 w30 w38 w40 w48 w50 w58 w60 : BitVec 64)
    (hperm : P ⊢ (ptsToUninit pbPtr 8 ∗ ptsToU64 (pbPtr + 8#64) .full w08 ∗
      (ptsToU64 (pbPtr + 0x10#64) .full w10 ∗ (ptsToU64 (pbPtr + 0x18#64) .full w18 ∗
        (ptsToU64 (pbPtr + 0x20#64) .full w20 ∗ (ptsToU64 (pbPtr + 0x28#64) .full w28 ∗
          (ptsToU64 (pbPtr + 0x30#64) .full w30 ∗ (ptsToU64 (pbPtr + 0x38#64) .full w38 ∗
            (ptsToU64 (pbPtr + 0x40#64) .full w40 ∗ (ptsToU64 (pbPtr + 0x48#64) .full w48 ∗
              (ptsToU64 (pbPtr + 0x50#64) .full w50 ∗ (ptsToU64 (pbPtr + 0x58#64) .full w58 ∗
                (ptsToU64 (pbPtr + 0x60#64) .full w60 ∗ ptsToUninit (pbPtr + 0x68#64) 120)))))))))))) ∗ R)
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsToUninit pbPtr 0xe0 ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  have j := bupd_join_u64 pbPtr 0x60 120 128 w60 (bupd_intro _)
  have j := bupd_join_u64 pbPtr 0x58 128 136 w58 j; have j := bupd_join_u64 pbPtr 0x50 136 144 w50 j
  have j := bupd_join_u64 pbPtr 0x48 144 152 w48 j; have j := bupd_join_u64 pbPtr 0x40 152 160 w40 j
  have j := bupd_join_u64 pbPtr 0x38 160 168 w38 j; have j := bupd_join_u64 pbPtr 0x30 168 176 w30 j
  have j := bupd_join_u64 pbPtr 0x28 176 184 w28 j; have j := bupd_join_u64 pbPtr 0x20 184 192 w20 j
  have j := bupd_join_u64 pbPtr 0x18 192 200 w18 j; have j := bupd_join_u64 pbPtr 0x10 200 208 w10 j
  have j := bupd_join_u64 pbPtr 0x08 208 0xd8 w08 j
  have hall : (ptsToUninit pbPtr 8 ∗ ptsToU64 (pbPtr + 8#64) .full w08 ∗
      (ptsToU64 (pbPtr + 0x10#64) .full w10 ∗ (ptsToU64 (pbPtr + 0x18#64) .full w18 ∗
        (ptsToU64 (pbPtr + 0x20#64) .full w20 ∗ (ptsToU64 (pbPtr + 0x28#64) .full w28 ∗
          (ptsToU64 (pbPtr + 0x30#64) .full w30 ∗ (ptsToU64 (pbPtr + 0x38#64) .full w38 ∗
            (ptsToU64 (pbPtr + 0x40#64) .full w40 ∗ (ptsToU64 (pbPtr + 0x48#64) .full w48 ∗
              (ptsToU64 (pbPtr + 0x50#64) .full w50 ∗ (ptsToU64 (pbPtr + 0x58#64) .full w58 ∗
                (ptsToU64 (pbPtr + 0x60#64) .full w60 ∗ ptsToUninit (pbPtr + 0x68#64) 120)))))))))))) ⊢
      |==> ptsToUninit pbPtr 0xe0 :=
    Entails.trans (sepConj_mono_right _ j) (Entails.trans (bupd_frame_l _ _)
      (bupd_mono (Entails.of_eq (ptsToUninit_add (m := 8) (n := 0xd8) (by decide)).symm)))
  exact reaches_bupd_in hall hperm hk

omit [SepPersistent ctx] in
theorem forget_e0_918 {pc : BitVec 64} {rb : MachineRegs} {P R : SepProp}
    {post : BitVec 64 → SepProp} (sp0 we0 w918 : BitVec 64)
    (hperm : P ⊢ (ptsToUninit sp0 0xe0 ∗ ptsToU64 (sp0 + 0xe0#64) .full we0 ∗
      ptsToUninit (sp0 + 0xe8#64) 0x828 ∗ ptsToU64 (sp0 + 0x918#64) .full w918) ∗ R)
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ (ptsToUninit sp0 0x910 ∗ ptsToUninit (sp0 + 0x918#64) 8) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) hperm)) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0xe0#64) we0) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0x918#64) w918) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xe0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xe8 0x828 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact jump_join hk (by simp only [Nat.reduceAdd]; sep_perm)

/-! ## 2. Nested `Vec<Vec<u8>>` Error Drop (`0x1898..0x18dc`) & `0x0564` `uc` Dealloc -/

private theorem arm5_drop_body_18b0 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (pa sa : Nat) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) (hven : pl.veneerAt statesFromPbAtom.id 0x18c0 = none)
    (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0) (p : List (BitVec 8)) (ps : List (List (BitVec 8)))
    (curPtr : BitVec 64) (rb : MachineRegs) (R_loop : SepProp) (_hcur_al : curPtr.toNat % 8 = 0)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx21 : rb.x21 = curPtr + 8#64) (hx27 : rb.x27 = BitVec.ofNat 64 (p :: ps).length)
    (h18a4 : ∀ rb1 : MachineRegs, CsStatesFrame rb0 rb1 → rb1.sp = rb0.sp - 0x980#64 →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = curPtr + 8#64 →
      rb1.x23 = rb.x23 → rb1.x25 = rb.x25 → rb1.x26 = rb.x26 → rb1.x27 = BitVec.ofNat 64 (p :: ps).length →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x18a4#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
          ptsToUninit curPtr 24 ∗ SpqrByteVecSliceOwn m.Block (curPtr + 24#64) .full ps ∗
          m.Heap pa sa ∗ R_loop) post) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x18b0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        SpqrByteVecSliceOwn m.Block curPtr .full (p :: ps) ∗ m.Heap pa sa ∗ R_loop) post := by
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  refine reaches_bupd_in (byteVecSlice_cons_to_dropSlot m curPtr p ps) (by sep_frame; exact Entails.rfl) ?_
  refine open_dropVecSlot_in m curPtr (by sep_frame; exact Entails.rfl) fun ic ibuf ilen hcur24 hic63 hibuf_ne _ => ?_
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x21 := curPtr + 8#64, x27 := BitVec.ofNat 64 (p :: ps).length } := by
    cases rb; subst hsp hx21 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x18b4; sym_branch hbr_ic
  · have hic0 := cbz_zero_of_lt hic63 hbr_ic; subst hic0; simp only [↓reduceIte, emp_sepConj]
    refine reaches_bupd_in (forget_vec_hdr24 curPtr 0#64 ibuf ilen hcur24) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (h18a4 _ (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl) (by sep_perm)
  · have hic_ne := cbz_ne_zero hbr_ic; simp only [hic_ne, ↓reduceIte]
    sym_steps to 0x18c0; sym_call (dealloc_no_refund_ok deps ibuf ic pa sa)
    have hcs_d := ‹CalleeSavedPreserved _ _›; sym_steps to 0x18a4
    refine reaches_bupd_in (forget_vec_hdr24 curPtr (BitVec.ofNat 64 ic) ibuf ilen hcur24)
      (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (h18a4 _ (csStatesFrame_after_call hcsF hcs_d) rfl rfl rfl rfl rfl rfl rfl rfl) (by sep_perm)

private theorem arm5_drop_loop_18b0 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (pa sa : Nat) {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) (hven : pl.veneerAt statesFromPbAtom.id 0x18c0 = none)
    (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0) (p : List (BitVec 8)) (ps : List (List (BitVec 8)))
    (curPtr : BitVec 64) (rb : MachineRegs) (R_loop : SepProp) (hcur_al : curPtr.toNat % 8 = 0)
    (hcur_bnd : curPtr.toNat + (p :: ps).length * 24 ≤ 2 ^ 64) (hlen24 : (p :: ps).length * 24 < 2 ^ 63)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx21 : rb.x21 = curPtr + 8#64) (hx27 : rb.x27 = BitVec.ofNat 64 (p :: ps).length)
    (hk : ∀ rbEnd : MachineRegs, CsStatesFrame rb0 rbEnd → rbEnd.sp = rb0.sp - 0x980#64 →
      rbEnd.x19 = rb.x19 → rbEnd.x20 = rb.x20 → rbEnd.x23 = rb.x23 → rbEnd.x25 = rb.x25 → rbEnd.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x18c8#64)
        (ctx ∗ regsOwn rbEnd ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
          ptsToUninit curPtr ((p :: ps).length * 24) ∗ m.Heap pa sa ∗ R_loop) post) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x18b0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        SpqrByteVecSliceOwn m.Block curPtr .full (p :: ps) ∗ m.Heap pa sa ∗ R_loop) post := by
  induction ps generalizing p curPtr rb R_loop with
  | nil =>
    refine arm5_drop_body_18b0 deps rb0 pa sa hcode hven hsp0_16 p [] curPtr rb R_loop
      hcur_al hcsF hsp hx21 hx27 fun rb1 hcs1 hsp1 hx19_1 hx20_1 hx21_1 hx23_1 hx25_1 hx26_1 hx27_1 => ?_
    have hrb1 : rb1 = { rb1 with sp := rb0.sp - 0x980#64, x21 := curPtr + 8#64, x27 := 1#64 } := by
      change rb1.x27 = 1#64 at hx27_1; cases rb1; subst hsp1 hx21_1 hx27_1; rfl
    conv in regsOwn _ => rw [hrb1]
    sym_steps to 0x18ac; sym_branch hbr_eq; dsimp only [SpqrByteVecSliceOwn]
    exact jump_join (hk _ (csStatesFrame_step hcs1 _) rfl hx19_1 hx20_1 hx23_1 hx25_1 hx26_1)
      (by simp only [List.length_singleton, Nat.one_mul, emp_sepConj]; sep_perm)
  | cons p2 ps2 ih =>
    have hlen_c : (p :: p2 :: ps2).length = (p2 :: ps2).length + 1 := rfl
    have hc2 : (p2 :: ps2).length = ps2.length + 1 := rfl
    refine arm5_drop_body_18b0 deps rb0 pa sa hcode hven hsp0_16 p (p2 :: ps2) curPtr rb R_loop
      hcur_al hcsF hsp hx21 hx27 fun rb1 hcs1 hsp1 hx19_1 hx20_1 hx21_1 hx23_1 hx25_1 hx26_1 hx27_1 => ?_
    have hrb1 : rb1 =
        { rb1 with
          sp := rb0.sp - 0x980#64, x21 := curPtr + 8#64, x27 := BitVec.ofNat 64 ((p2 :: ps2).length + 1) } := by
      cases rb1; rw [hlen_c] at hx27_1; subst hsp1 hx21_1 hx27_1; rfl
    conv in regsOwn _ => rw [hrb1]
    have hsub1 : BitVec.ofNat 64 ((p2 :: ps2).length + 1) - 1#64 = BitVec.ofNat 64 (p2 :: ps2).length := by
      rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ 1#64
    sym_steps to 0x18ac; rw [hlen_c] at hlen24 hcur_bnd; sym_branch hbr_eq
    · exfalso; rw [hc2] at hlen24
      have := (ofNat64_eq_iff_of_lt (by omega) (by decide)).mp (beq_iff_eq.mp hbr_eq); omega
    · have hnext_al : (curPtr + 24#64).toNat % 8 = 0 := by
        rw [BitVec.toNat_add_of_lt (by rw [hc2] at hcur_bnd; change curPtr.toNat + 24 < 2 ^ 64; omega)]
        change (curPtr.toNat + 24) % 8 = 0; omega
      have hnext_bnd : (curPtr + 24#64).toNat + (p2 :: ps2).length * 24 ≤ 2 ^ 64 := by
        rw [hc2] at hcur_bnd ⊢
        rw [BitVec.toNat_add_of_lt (by change curPtr.toNat + 24 < 2 ^ 64; omega)]
        change curPtr.toNat + 24 + (ps2.length + 1) * 24 ≤ 2 ^ 64; omega
      have hx21_next : curPtr + BitVec.ofNat 64 (8 + 24) = (curPtr + 24#64) + 8#64 := by bv_omega
      refine jump_join (ih p2 (curPtr + 24#64) _ (ptsToUninit curPtr 24 ∗ R_loop)
        hnext_al hnext_bnd (by omega) (csStatesFrame_step hcs1 _) rfl hx21_next hsub1
        fun rbEnd hcsE hspE hx19E hx20E hx23E hx25E hx26E => ?_) (by sep_perm)
      have hm24 : (ptsToUninit curPtr 24 ∗ ptsToUninit (curPtr + 24#64) ((p2 :: ps2).length * 24)) =
          ptsToUninit curPtr ((p :: p2 :: ps2).length * 24) := by
        rw [← ptsToUninit_add (by rw [hc2] at hlen24 ⊢; omega)]; congr 1; rw [hc2, hlen_c]; omega
      refine reaches_rw_in (Entails.of_eq hm24) (by sep_frame; exact Entails.rfl) ?_
      exact jump_join (hk rbEnd hcsE hspE (hx19E.trans hx19_1) (hx20E.trans hx20_1)
        (hx23E.trans hx23_1) (hx25E.trans hx25_1) (hx26E.trans hx26_1)) (by sep_perm)

theorem arm5_drop_rhdr_1898 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr bufPts : BitVec 64)
    (capPts : Nat) (vecs : List (List (BitVec 8))) (pb : V1State) (err : Error) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hwit : ∀ w25 : BitVec 64, emp ⊢ SpqrErrWitness rb.x26 vecNoneNicheWord w25 err)
    (hle : vecs.length ≤ capPts) (hcap24 : capPts * 24 < 2 ^ 63) (hbuf_ne : bufPts ≠ 0#64)
    (hbuf_al : bufPts.toNat % 8 = 0) (hbuf_bnd : bufPts.toNat + capPts * 24 ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = bufPts) (hx23 : rb.x23 = BitVec.ofNat 64 capPts) (hx27 : rb.x27 = BitVec.ofNat 64 vecs.length)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa) (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1898#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        (if capPts = 0 then emp
         else SpqrByteVecSliceOwn m.Block bufPts .full vecs ∗
           ptsToUninit (bufPts + BitVec.ofNat 64 (vecs.length * 24)) ((capPts - vecs.length) * 24) ∗
           m.Block bufPts (capPts * 24)) ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  have hsp0_16 := hb.sp0_align16
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hven_c0 := hpl.ven_states_from_pb 0x18c0 (by decide)
  have _hven_dc := hpl.ven_states_from_pb 0x18dc (by decide)
  suffices h18c8 : ∀ rbM : MachineRegs, CsStatesFrame rb0 rbM → rbM.sp = rb0.sp - 0x980#64 →
      rbM.x19 = sretPtr → rbM.x20 = bufPts → rbM.x23 = BitVec.ofNat 64 capPts → rbM.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x18c8#64)
        (ctx ∗ regsOwn rbM ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
          ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
          (if capPts = 0 then emp else ptsToUninit bufPts (capPts * 24) ∗ m.Block bufPts (capPts * 24)) ∗
          ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
        (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
          (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) by
    have hrb : rb =
        { rb with
          sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := bufPts,
          x23 := BitVec.ofNat 64 capPts, x27 := BitVec.ofNat 64 vecs.length } := by
      cases rb; subst hsp hx19 hx20 hx23 hx27; rfl
    conv in regsOwn _ => rw [hrb]
    sym_steps to 0x1898; sym_branch hbr_len
    · have hv_nil := List.eq_nil_of_length_eq_zero (cbz_zero_of_lt (by omega) hbr_len); subst hv_nil
      simp only [List.length_nil, Nat.zero_mul, Nat.sub_zero, BitVec.add_zero]
      by_cases hc0 : capPts = 0
      · subst hc0; exact jump_join (h18c8 _ (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl)
          (by simp only [↓reduceIte]; sep_perm)
      · simp only [hc0, ↓reduceIte, SpqrByteVecSliceOwn, emp_sepConj]
        exact jump_join (h18c8 _ (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl)
          (by simp only [hc0, ↓reduceIte]; sep_perm)
    · have hv_ne := cbz_ne_zero hbr_len; have hc_ne : capPts ≠ 0 := by omega
      cases vecs with
      | nil => exact absurd rfl hv_ne
      | cons p ps =>
        simp only [hc_ne, ↓reduceIte]; sym_steps to 0x18b0
        refine jump_join (arm5_drop_loop_18b0 deps rb0 pa sa hcode hven_c0 hsp0_16 p ps bufPts _
          (ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
            ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
            ptsToUninit (bufPts + BitVec.ofNat 64 ((p :: ps).length * 24)) ((capPts - (p :: ps).length) * 24) ∗
            m.Block bufPts (capPts * 24) ∗ ptsToUninit pbPtr 0xe0)
          hbuf_al (by omega) (by omega) (csStatesFrame_step hcsF _) rfl rfl rfl
          fun rbEnd hcsE hspE hx19E hx20E hx23E _ hx26E => ?_) (by sep_perm)
        have hm_all : (ptsToUninit bufPts ((p :: ps).length * 24) ∗
            ptsToUninit (bufPts + BitVec.ofNat 64 ((p :: ps).length * 24)) ((capPts - (p :: ps).length) * 24)) =
            ptsToUninit bufPts (capPts * 24) := by
          rw [← ptsToUninit_add (by omega)]; congr 1; have : (p :: ps).length ≤ capPts := hle; omega
        refine reaches_rw_in (Entails.of_eq hm_all) (by sep_frame; exact Entails.rfl) ?_
        exact jump_join (h18c8 rbEnd hcsE hspE hx19E hx20E hx23E hx26E) (by simp only [hc_ne, ↓reduceIte]; sep_perm)
  intro rbM hcsM hspM hx19M hx20M hx23M hx26M
  have hrbM : rbM =
      { rbM with
        sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := bufPts,
        x23 := BitVec.ofNat 64 capPts, x26 := rb.x26 } := by
    cases rbM; dsimp only at hspM hx19M hx20M hx23M hx26M; subst hspM hx19M hx20M hx23M hx26M; rfl
  conv in regsOwn _ => rw [hrbM]
  sym_steps to 0x18c8; sym_branch hbr_cap
  · have hc0 := cbz_zero_of_lt (by omega) hbr_cap; subst hc0; simp only [↓reduceIte, emp_sepConj]
    exact jump_join (arm5_err_18e0 (deps := deps) rb0 _ pbPtr sretPtr pb err physAvail slotsAvail pa sa
      hcode hb herr (hwit _) (csStatesFrame_step hcsM _) rfl rfl hpa hsa) (by sep_perm)
  · have hc_ne := cbz_ne_zero hbr_cap; simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x18dc; rw [mul24_shift_eq hcap24]
    sym_call (dealloc_no_refund_ok deps bufPts (capPts * 24) pa sa)
    exact jump_join (arm5_err_18e0 (deps := deps) rb0 _ pbPtr sretPtr pb err physAvail slotsAvail pa sa
      hcode hb herr (hwit _) (csStatesFrame_after_call hcsM ‹_›) rfl rfl hpa hsa) (by sep_perm)

theorem arm5_free_uc_0564 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr bufPts ptrRk ptrMk : BitVec 64)
    (capPts capRk capMk : Nat) (a : ProtoAuthenticator) (vecs : List (List (BitVec 8)))
    (pb : V1State) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode))
    (hle : vecs.length ≤ capPts) (hcap24 : capPts * 24 < 2 ^ 63) (hbuf_ne : bufPts ≠ 0#64)
    (hbuf_al : bufPts.toNat % 8 = 0) (hbuf_bnd : bufPts.toNat + capPts * 24 ≤ 2 ^ 64)
    (hrk_le : a.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63)
    (hprk_ne : ptrRk ≠ 0#64) (hprk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64)
    (hmk_le : a.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = bufPts)
    (hx21 : rb.x21 = BitVec.ofNat 64 capMk) (hx22 : rb.x22 = ptrMk)
    (hx23 : rb.x23 = BitVec.ofNat 64 capPts) (hx24 : rb.x24 = BitVec.ofNat 64 capRk)
    (hx26 : rb.x26 = ptrRk) (hx27 : rb.x27 = BitVec.ofNat 64 vecs.length) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0564#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        (if capRk = 0 then emp else ptsTo ptrRk .full a.rootKey ∗
          ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block ptrRk capRk) ∗
        (if capMk = 0 then emp else ptsTo ptrMk .full a.macKey ∗
          ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk) ∗
        (if capPts = 0 then emp else SpqrByteVecSliceOwn m.Block bufPts .full vecs ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 (vecs.length * 24)) ((capPts - vecs.length) * 24) ∗
          m.Block bufPts (capPts * 24)) ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  have hsp0_16 := hb.sp0_align16
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven74 := hpl.ven_states_from_pb 0x0574 (by decide)
  have _hven88 := hpl.ven_states_from_pb 0x0588 (by decide)
  refine reaches_bupd_in (reclaim_ite_buf m ptrRk a.rootKey capRk hrk_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (reclaim_ite_buf m ptrMk a.macKey capMk hmk_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
  suffices h0578 : ∀ rb1 : MachineRegs, CsStatesFrame rb0 rb1 → rb1.sp = rb0.sp - 0x980#64 →
      rb1.x19 = sretPtr → rb1.x20 = bufPts → rb1.x21 = BitVec.ofNat 64 capMk → rb1.x22 = ptrMk →
      rb1.x23 = BitVec.ofNat 64 capPts → rb1.x27 = BitVec.ofNat 64 vecs.length →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0578#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
          ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
          (if capMk = 0 then emp else ptsToUninit ptrMk capMk ∗ m.Block ptrMk capMk) ∗
          (if capPts = 0 then emp else SpqrByteVecSliceOwn m.Block bufPts .full vecs ∗
            ptsToUninit (bufPts + BitVec.ofNat 64 (vecs.length * 24)) ((capPts - vecs.length) * 24) ∗
            m.Block bufPts (capPts * 24)) ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail)
        (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
          (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) by
    have hrb : rb =
        { rb with
          sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := bufPts,
          x21 := BitVec.ofNat 64 capMk, x22 := ptrMk, x23 := BitVec.ofNat 64 capPts,
          x24 := BitVec.ofNat 64 capRk, x26 := ptrRk, x27 := BitVec.ofNat 64 vecs.length } := by
      cases rb; subst hsp hx19 hx20 hx21 hx22 hx23 hx24 hx26 hx27; rfl
    conv in regsOwn _ => rw [hrb]
    sym_steps to 0x0564; sym_branch hbr_rk
    · simp only [cbz_zero_of_lt hcrk63 hbr_rk, ↓reduceIte, emp_sepConj]
      exact jump_join (h0578 _ (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl) (by sep_perm)
    · have hcrk_nz := cbz_ne_zero hbr_rk; simp only [hcrk_nz, ↓reduceIte]; sym_steps to 0x0574
      sym_call (dealloc_no_refund_ok deps ptrRk capRk physAvail slotsAvail)
      exact jump_join (h0578 _ (csStatesFrame_after_call hcsF ‹_›) rfl rfl rfl rfl rfl rfl rfl) (by sep_perm)
  intro rb1 hcs1 hsp1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx27_1
  have hrb1 : rb1 =
      { rb1 with
        sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := bufPts,
        x21 := BitVec.ofNat 64 capMk, x22 := ptrMk, x23 := BitVec.ofNat 64 capPts,
        x27 := BitVec.ofNat 64 vecs.length } := by
    cases rb1; subst hsp1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx27_1; rfl
  conv in regsOwn _ => rw [hrb1]
  sym_steps to 0x0578; sym_branch hbr_mk
  · simp only [cbz_zero_of_lt hcmk63 hbr_mk, ↓reduceIte, emp_sepConj]; sym_steps to 0x1898
    exact jump_join (arm5_drop_rhdr_1898 deps rb0 _ pbPtr sretPtr bufPts capPts vecs pb .msgDecode
      physAvail slotsAvail physAvail slotsAvail hpl hcode hb herr (fun w25 => spqrErrWitness_msgDecode _ w25)
      hle hcap24 hbuf_ne hbuf_al hbuf_bnd (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl (by omega) (by omega))
      (by sep_perm)
  · have hcmk_nz := cbz_ne_zero hbr_mk; simp only [hcmk_nz, ↓reduceIte]; sym_steps to 0x0588
    sym_call (dealloc_no_refund_ok deps ptrMk capMk physAvail slotsAvail)
    have hcs2 := csStatesFrame_after_call hcs1 ‹CalleeSavedPreserved _ _›; sym_steps to 0x1898
    exact jump_join (arm5_drop_rhdr_1898 deps rb0 _ pbPtr sretPtr bufPts capPts vecs pb .msgDecode
      physAvail slotsAvail physAvail slotsAvail hpl hcode hb herr (fun w25 => spqrErrWitness_msgDecode _ w25)
      hle hcap24 hbuf_ne hbuf_al hbuf_bnd (csStatesFrame_step hcs2 _) rfl rfl rfl rfl rfl (by omega) (by omega))
      (by sep_perm)

/-! ## 3. `PolyDecoder::from_pb` Call Seam (`0x174c..0x177c`) -/

private theorem arm5_after_dec_1774 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr dstRk dstMk w28 : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.NoHeaderReceived) (u : V1State.Unchunked.NoHeaderReceived)
    (a : ProtoAuthenticator) (rhdr : PolynomialDecoder) (res : Except PolynomialError PolyDecoder)
    (physAvail slotsAvail pa3 sa3 : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hpb : pb.innerState = some (.noHeaderReceived v)) (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrhdr : v.receivingHdr = some rhdr) (hptsN : rhdr.ptsNeeded = 0x30#32)
    (hres : PolyDecoder.fromPb (pbToProtoPolyDecoder rhdr) = .ok res)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 0x980#64) + 0x770#64) (hx25 : rb.x25 = BitVec.ofNat 64 a.macKey.length)
    (hx26 : rb.x26 = dstRk) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤ pa3)
    (hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa3) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1774#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xb0 ∗ ptsToU64 (sp0 + 0xb0#64) .full dstMk ∗ ptsToUninit (sp0 + 0xb8#64) 0x28 ∗
        ptsToU64 (sp0 + 0xe0#64) .full u.epoch ∗ ptsToUninit (sp0 + 0xe8#64) 0x10 ∗
        ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗ ptsToUninit (sp0 + 0x100#64) 0x670 ∗
        PolyDecoderFromPbOutOwn m.Block (sp0 + 0x770#64) res ∗ ptsToUninit (sp0 + 0x900#64) 0x10 ∗
        ptsToU64 (sp0 + 0x918#64) .full w28 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa3 sa3)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hsp0_16 : sp0.toNat % 16 = 0 := hb.sp0_align16
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x20 := sp0 + 0x770#64,
        x25 := BitVec.ofNat 64 a.macKey.length, x26 := dstRk, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx20 hx25 hx26 hx29 ⊢
    subst hsp hx19 hx25 hx26; rw [hx20, hx29]
  conv in regsOwn _ => rw [hrb]
  cases res with
  | error perr =>
    dsimp only [PolyDecoderFromPbOutOwn]
    refine Reaches.mono_pre (show _ ⊢ ⌜(sp0 + 0x770#64).toNat + 0x190 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun _ => ?_)
    sym_steps to 0x177c; sym_branch hbr_err
    refine reaches_bupd_in (forget_u64 (sp0 + 0xe0#64) u.epoch) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (sp0 + 0xb8#64) 0x28 8 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (sp0 + 0xb8#64) 0x30 0x10 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 (sp0 + 0x770#64) vecNoneNicheWord) (by sep_frame; exact Entails.rfl) ?_
    have hf1 : ptsToU8 ((sp0 + 0x770#64) + 8#64) .full (polyErrTagByte perr) ⊢ |==> ptsToUninit (sp0 + 0x778#64) 1 := by
      rw [show (sp0 + 0x770#64) + 8#64 = sp0 + 0x778#64 by rw [BitVec.add_assoc]; rfl]
      exact ptsTo_uninit_of_full (sp0 + 0x778#64) [polyErrTagByte perr]
    refine reaches_bupd_in hf1 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (sp0 + 0x100#64) 0x670 8 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (sp0 + 0x100#64) 0x678 1 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (sp0 + 0x100#64) 0x679 (0x190 - 9) (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (sp0 + 0x100#64) 0x800 0x10 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 (sp0 + 0x918#64) w28) (by sep_frame; exact Entails.rfl) ?_
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
        hrhdr, hptsN, HEADER_SIZE, AUTHENTICATOR_MACSIZE, huc,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.from_pb, hauth,
        decoderFromPbStateDecode, spqrPolyApi, spqrAuthApi, hres,
        StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
    exact jump_join (arm5_err_28d4 deps rb0 _ pbPtr sretPtr dstRk dstMk a pb physAvail slotsAvail pa3 sa3
      hpl hcode hb herr (csStatesFrame_step hcsF _) rfl rfl rfl rfl hpa_fin hsa_fin)
      (by simp only [Nat.reduceAdd, sp0]; sep_perm)
  | ok dec =>
    dsimp only [PolyDecoderFromPbOutOwn]
    refine reaches_rw_in (unpack_polyDecoderOwn m.Block (sp0 + 0x770#64) dec) (by sep_frame; exact Entails.rfl) ?_
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun cap0 => Reaches.exists_left fun mid376 => Reaches.exists_left fun dpad7 => ?_
    refine Reaches.mono_pre (show _ ⊢ ⌜(sp0 + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 ∧ cap0 < 2 ^ 63 ∧
      mid376.length = 376 ∧ dpad7.length = 7⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, hc0_63, hmid376, hdpad7⟩ => ?_)
    obtain ⟨hu8_eq, hwDone_tr⟩ := u64_u8_pad7_eq (sp0 + 0x8f8#64) (if dec.isComplete then 1#8 else 0#8) dpad7 hdpad7
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hu8_eq ⊢
    refine reaches_rw_in (Entails.of_eq hu8_eq) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x177c; sym_branch hbr_ok
    · exact False.elim (ofNat64_ne_nicheMinus1 hc0_63 ((cmn_minus1_beq_iff _).mp hbr_ok))
    · exact jump_join (arm5_ok_1780 deps rb0 _ pbPtr sretPtr dstRk dstMk w28
        (word64OfBytesLE ((if dec.isComplete then 1#8 else 0#8) :: dpad7) 0)
        pb v u a rhdr dec cap0 mid376 physAvail slotsAvail pa3 sa3
        hpl hcode hb hpb huc hauth hrhdr hptsN hres hmid376 hwDone_tr
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl hpa_fin hsa_fin)
        (by dsimp only [sp0]; sep_perm)

theorem arm5_call_dec_174c (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr dstRk dstMk bufPts w28 : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.NoHeaderReceived) (u : V1State.Unchunked.NoHeaderReceived)
    (a : ProtoAuthenticator) (rhdr : PolynomialDecoder) (capPts : Nat) (pad7 : List (BitVec 8))
    (physAvail slotsAvail pa2 sa2 : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hpb : pb.innerState = some (.noHeaderReceived v)) (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrhdr : v.receivingHdr = some rhdr) (hptsN : rhdr.ptsNeeded = 0x30#32) (hpad7 : pad7.length = 7)
    (hw28 : w28 = word64OfBytesLE ((if (pbToProtoPolyDecoder rhdr).isComplete then 1#8 else 0#8) :: pad7) 0)
    (hle : (pbToProtoPolyDecoder rhdr).pts.length ≤ capPts) (hcap24 : capPts * 24 < 2 ^ 63)
    (hbuf_ne : bufPts ≠ 0#64) (hbuf_al : bufPts.toNat % 8 = 0) (hbuf_bnd : bufPts.toNat + capPts * 24 ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = bufPts) (hx23 : rb.x23 = BitVec.ofNat 64 capPts)
    (hx25 : rb.x25 = BitVec.ofNat 64 a.macKey.length) (hx26 : rb.x26 = dstRk)
    (hx27 : rb.x27 = BitVec.ofNat 64 (pbToProtoPolyDecoder rhdr).pts.length)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hd8 : rb.simd.v8.truncate 64 =
      word64OfBytesLE (leBytes32 (pbToProtoPolyDecoder rhdr).ptsNeeded ++ leBytes32 (pbToProtoPolyDecoder rhdr).polys) 0)
    (hpa2 : deps.decPhysNeed (pbToProtoPolyDecoder rhdr) ≤ pa2)
    (hsa2 : deps.decSlotsNeed (pbToProtoPolyDecoder rhdr) ≤ sa2)
    (hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤ pa2 - deps.decPhysNeed (pbToProtoPolyDecoder rhdr))
    (hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa2 - deps.decSlotsNeed (pbToProtoPolyDecoder rhdr)) :
    let sp0 := rb0.sp - 0x980#64; let dpb := pbToProtoPolyDecoder rhdr
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x174c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xb0 ∗ ptsToU64 (sp0 + 0xb0#64) .full dstMk ∗ ptsToUninit (sp0 + 0xb8#64) 0x28 ∗
        ptsToU64 (sp0 + 0xe0#64) .full u.epoch ∗ ptsToUninit (sp0 + 0xe8#64) 0x10 ∗
        ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗ ptsToUninit (sp0 + 0x100#64) 0x810 ∗
        ptsToU64 (sp0 + 0x918#64) .full w28 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        (if capPts = 0 then emp else SpqrByteVecSliceOwn m.Block bufPts .full dpb.pts ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 (dpb.pts.length * 24)) ((capPts - dpb.pts.length) * 24) ∗
          m.Block bufPts (capPts * 24)) ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa2 sa2)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only
  set sp0 := rb0.sp - 0x980#64; set dpb := pbToProtoPolyDecoder rhdr
  have hsp0_16 : sp0.toNat % 16 = 0 := hb.sp0_align16; have hsp0_bnd : sp0.toNat + 0x980 ≤ 2 ^ 64 := hb.sp0_bound
  have hsn : deps.decStackNeed ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven := hpl.ven_states_from_pb 0x1770 (by decide)
  have h580_bnd : (sp0 + 0x580#64).toNat + 0x28 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h770_bnd : (sp0 + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h918_bnd : (sp0 + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have sp_at (o m1 n1 : Nat) (h : m1 + n1 ≤ 2 ^ 64 := by decide) :
      ptsToUninit (sp0 + BitVec.ofNat 64 o) (m1 + n1) =
        (ptsToUninit (sp0 + BitVec.ofNat 64 o) m1 ∗ ptsToUninit (sp0 + BitVec.ofNat 64 (o + m1)) n1) := by
    rw [ptsToUninit_add h, BitVec.add_assoc, BitVec.ofNat_add]
  rw [sp_at 0x100 0x480 0x390, sp_at 0x580 8 0x388, sp_at 0x588 8 0x380, sp_at 0x590 8 0x378,
    sp_at 0x598 8 0x370, sp_at 0x5a0 8 0x368, sp_at 0x5a8 0x1c8 0x1a0, sp_at 0x770 0x190 0x10]
  simp only [Nat.reduceAdd]
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x20 := bufPts, x23 := BitVec.ofNat 64 capPts,
        x25 := BitVec.ofNat 64 a.macKey.length, x26 := dstRk,
        x27 := BitVec.ofNat 64 dpb.pts.length, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0, dpb] at hsp hx19 hx20 hx23 hx25 hx26 hx27 hx29 ⊢
    subst hsp hx19 hx20 hx23 hx25 hx26 hx27; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  sym_steps to 0x1770
  have hpack_dpb : (ptsToU64 (sp0 + 0x580#64) .full (BitVec.ofNat 64 capPts) ∗
      ptsToU64 (sp0 + 0x588#64) .full bufPts ∗ ptsToU64 (sp0 + 0x590#64) .full (BitVec.ofNat 64 dpb.pts.length) ∗
      ptsToU64 (sp0 + 0x598#64) .full (rb.simd.v8.truncate 64) ∗ ptsToU64 (sp0 + 0x5a0#64) .full w28 ∗
      (if capPts = 0 then emp else SpqrByteVecSliceOwn m.Block bufPts .full dpb.pts ∗
        ptsToUninit (bufPts + BitVec.ofNat 64 (dpb.pts.length * 24)) ((capPts - dpb.pts.length) * 24) ∗
        m.Block bufPts (capPts * 24))) ⊢ ProtoPolyDecoderOwn m.Block (sp0 + 0x580#64) .full dpb := by
    rw [hd8, hw28, ← u64_pair32_eq (sp0 + 0x598#64) dpb.ptsNeeded dpb.polys,
      ← (u64_u8_pad7_eq (sp0 + 0x5a0#64) (if dpb.isComplete then 1#8 else 0#8) pad7 hpad7).1]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    unfold ProtoPolyDecoderOwn SpqrNestedByteVecOwn
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ↓reduceIte]
    refine Entails.trans ?_ (sepExists_intro _ pad7)
    refine pure_sepConj_intro_left ⟨h580_bnd, hpad7⟩ ?_
    refine Entails.trans (show _ ⊢ (ptsToU64 (sp0 + 0x580#64) .full (BitVec.ofNat 64 capPts) ∗
      ptsToU64 (sp0 + 0x588#64) .full bufPts ∗ ptsToU64 (sp0 + 0x590#64) .full (BitVec.ofNat 64 dpb.pts.length) ∗
      (if capPts = 0 then emp else SpqrByteVecSliceOwn m.Block bufPts .full dpb.pts ∗
        ptsToUninit (bufPts + BitVec.ofNat 64 (dpb.pts.length * 24)) ((capPts - dpb.pts.length) * 24) ∗
        m.Block bufPts (capPts * 24))) ∗
      ptsToU32 (sp0 + 0x598#64) .full dpb.ptsNeeded ∗ ptsToU32 (sp0 + 0x59c#64) .full dpb.polys ∗
      ptsToU8 (sp0 + 0x5a0#64) .full (if dpb.isComplete then 1#8 else 0#8) ∗
      ptsTo (sp0 + 0x5a1#64) .full pad7 by sep_perm) (sepConj_mono_left _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ capPts)
    refine Entails.trans ?_ (sepExists_intro _ bufPts)
    exact pure_sepConj_intro_left ⟨by omega, hle, hcap24, hbuf_ne, hbuf_al, hbuf_bnd⟩ Entails.rfl
  refine reaches_rw_in hpack_dpb (by sep_frame; exact Entails.rfl) ?_
  obtain ⟨res, hres⟩ := polyDecoderFromPb_isOk dpb
  sym_call (deps.poly_dec_from_pb_ok (sp0 + 0x770#64) (sp0 + 0x580#64) dpb res pa2 sa2)
  have hcs_c := ‹CalleeSavedPreserved _ _›
  have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) hcs_c
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun pa3 => Reaches.exists_left fun sa3 => ?_
  refine Reaches.mono_pre (show _ ⊢ ⌜pa2 - deps.decPhysNeed dpb ≤ pa3 ∧ sa2 - deps.decSlotsNeed dpb ≤ sa3⌝ ∗ _
    by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨hpa3, hsa3⟩ => ?_)
  refine reaches_merge_uninit_in (sp0 + 0x100#64) 0x480 0x28 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0x100#64) 0x4a8 0x1c8 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  exact jump_join (arm5_after_dec_1774 deps rb0 _ pbPtr sretPtr dstRk dstMk w28
    pb v u a rhdr res physAvail slotsAvail pa3 sa3 hpl hcode hb hpb huc hauth hrhdr hptsN hres
    hcs1 rfl rfl rfl rfl rfl rfl
    (by omega) (by omega)) (by dsimp only [sp0]; sep_perm)

end Arm5b

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm5b
