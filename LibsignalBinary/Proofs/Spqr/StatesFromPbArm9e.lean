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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm9a
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm9b
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm9d
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 9 Post-`Ct1Sent::from_pb` Continuations (`StatesFromPbArm9e`)

Proves `arm9_err_1438_none`, `arm9_err_1438_some`, `arm9_after_ct1_0afc_none`, and
`arm9_after_ct1_0afc_some` (`0x0afc..0x0bb0`) for jump-table Arm `9` in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm9e

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc emp_sepConj sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error V1State States PolynomialDecoder ProtoPolynomialDecoder
  pbToProtoPolyDecoder spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecSliceOwn SpqrNestedByteVecOwn ProtoPolyDecoderOwn AuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (polyDecoderFromPb_isOk)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  Ct1SentResultOwn UnchunkedCt1SentOwn PolyDecoderFromPbOutOwn polyDecoderFromPbCallSpec
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom polyDecoderFromPbAtom SpqrStatesFromPbPlacement SpqrStatesFromPbDeps
  add_ofNat_bound ofNat64_ne_nicheMinus1 leBytes64_length ptsTo_leBytes64_pair
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  jump_join cmn_minus1_beq_iff reaches_bupd_in reaches_rw_in
  open_byteVec_in forget_u64 reclaim_ite_buf
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  leBytes64_word64_readSlice8 leBytes128_word128_readSlice16 readSlice_adj_append
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  SpqrErrWitness open_spqrErr_3u64_in
  statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed
  CsStatesFrame StatesCalleeSavedSlots StatesPostGoal csStatesFrame_step csStatesFrame_call
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (
  ArmEntryBounds materialize_bytes_in exec_err_20b8
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm9a (arm9_drop_dec_pts_1440)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm9b (arm9_err_drop_uc_1ab0)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm9d (merge_u8_pad7 arm9_ok_0bb4)

/-! ## 1. Pure Byte-Copy Helpers for `0x0aa4..0x0af4` and `0x0b18..0x0ba8` -/

theorem zext_byte0_truncate8 (bs : List (BitVec 8)) (h : 1 ≤ bs.length) :
    (((readSlice bs 0 1).getD 0 0#8).zeroExtend 64).truncate 8 = bs.getD 0 0#8 := by
  have htr : ∀ b : BitVec 8, (b.zeroExtend 64).truncate 8 = b := fun b => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [htr]
  rcases bs with _ | ⟨_, _⟩
  · simp at h
  · rfl

theorem writeSlice_b0_q1_x16_of_24 (dst24 src : List (BitVec 8))
    (hdst : dst24.length = 24) (hsrc : 24 ≤ src.length) :
    writeSlice (writeSlice (writeSlice dst24 0 [src.getD 0 0#8]) 1
        (leBytes128 (word128OfBytesLE (readSlice src 1 16) 0))) 16
      (leBytes64 (word64OfBytesLE (readSlice src 16 8) 0)) = src.take 24 := by
  rw [leBytes128_word128_readSlice16 src 1 (by omega),
    leBytes64_word64_readSlice8 src 16 (by omega)]
  unfold writeSlice readSlice
  rcases dst24 with _ | ⟨d0, dst23⟩
  · simp at hdst
  · rcases src with _ | ⟨s0, sRest⟩
    · simp at hsrc
    · simp only [List.length_cons] at hdst hsrc
      simp only [List.take_zero, List.nil_append, List.singleton_append, Nat.zero_add,
        List.length_singleton, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons]
      have hl16 : (sRest.take 16).length = 16 := by simp; omega
      have hl8 : ((sRest.drop 15).take 8).length = 8 := by simp; omega
      rw [hl16, hl8]
      simp only [Nat.reduceAdd, List.drop_succ_cons, List.cons_append]
      rw [show List.take 16 (s0 :: (sRest.take 16 ++ dst23.drop 16)) = s0 :: sRest.take 15 by
            simp only [List.take_succ_cons]
            rw [List.take_append_of_le_length (by omega), List.take_take]; simp,
        show List.drop 23 (sRest.take 16 ++ dst23.drop 16) = [] from
          List.drop_of_length_le (by simp [hl16, show dst23.length = 23 by omega]),
        List.append_nil, List.cons_append,
        show sRest.take 15 ++ (sRest.drop 15).take 8 = sRest.take 23 by
          have h := readSlice_adj_append sRest 0 15 8 (by omega)
          simpa [readSlice] using h]

theorem writeSlice_0_then_7_of_15 (b15 : List (BitVec 8)) (w0 w1 : BitVec 64)
    (hb15 : b15.length = 15) :
    writeSlice (writeSlice b15 0
        (leBytes64 (word64OfBytesLE (readSlice (leBytes64 w0 ++ leBytes64 w1) 1 8) 0))) 7
      (leBytes64 (word64OfBytesLE (readSlice (leBytes64 w0 ++ leBytes64 w1) 8 8) 0)) =
      (leBytes64 w0).drop 1 ++ leBytes64 w1 := by
  rw [leBytes64_word64_readSlice8 (leBytes64 w0 ++ leBytes64 w1) 1 (by simp),
    leBytes64_word64_readSlice8 (leBytes64 w0 ++ leBytes64 w1) 8 (by simp)]
  have hr8 : readSlice (leBytes64 w0 ++ leBytes64 w1) 8 8 = leBytes64 w1 := by
    unfold readSlice
    rw [List.drop_append, show (leBytes64 w0).length = 8 by simp, Nat.sub_self,
      List.drop_of_length_le (by simp), List.nil_append, List.drop_zero,
      List.take_of_length_le (by simp)]
  rw [hr8]
  set s8 := readSlice (leBytes64 w0 ++ leBytes64 w1) 1 8
  have hs8 : s8.length = 8 := readSlice_length (by simp)
  unfold writeSlice
  simp only [List.take_zero, List.nil_append, Nat.zero_add, hs8, leBytes64_length, Nat.reduceAdd]
  rw [List.take_append_of_le_length (by omega),
    List.drop_of_length_le (by simp [hs8, hb15]), List.append_nil]
  have hs8_7 : s8.take 7 = (leBytes64 w0).drop 1 := by
    dsimp only [s8]; unfold readSlice
    rw [List.take_take, show min 7 8 = 7 by decide, List.drop_append,
      show (1 - (leBytes64 w0).length : Nat) = 0 by simp, List.drop_zero,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  rw [hs8_7]

theorem eb4_getD0_eq (w0 w1 : BitVec 64) :
    (leBytes32 (BitVec.zeroExtend 32 ((readSlice (leBytes64 w0 ++ leBytes64 w1) 0 1).getD 0 0#8))).getD 0 0#8 =
      w0.truncate 8 := by
  have htr : ∀ b : BitVec 8, (leBytes32 (BitVec.zeroExtend 32 b)).getD 0 0#8 = b := fun b => by
    change (b.zeroExtend 32).extractLsb' 0 8 = b
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show i < 32 by omega]
  rw [htr]; rfl

theorem bupd_uninit_pair (a : BitVec 64) (m n tot : Nat) {P Q : SepProp}
    (hp : P ⊢ |==> ptsToUninit a m)
    (hq : Q ⊢ |==> ptsToUninit (a + BitVec.ofNat 64 m) n)
    (htot : m + n = tot := by decide) (h64 : tot ≤ 2 ^ 64 := by decide) :
    (P ∗ Q) ⊢ |==> ptsToUninit a tot := by
  subst htot
  refine Entails.trans (Carbon.sepConj_mono hp hq) ?_
  refine Entails.trans (Carbon.bupd_frame_r (ptsToUninit a m) _) ?_
  refine Entails.trans (Carbon.bupd_mono (Carbon.bupd_frame_l (ptsToUninit a m) _)) ?_
  rw [ptsToUninit_add h64]; exact Entails.of_eq (Carbon.bupd_trans _)

theorem bupd_uninit_pts (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo a .full bs ⊢ |==> ptsToUninit a n := by subst h; exact ptsTo_uninit_of_full a bs

theorem bupd_uninit_u64 (a : BitVec 64) (w : BitVec 64) :
    ptsToU64 a .full w ⊢ |==> ptsToUninit a 8 := bupd_uninit_pts a (leBytes64 w) 8 rfl

/-! ## 2. `0x1438..0x143c` Error Branch (`none` -> `0x20b8`, `some` -> `0x1440`) -/

theorem arm9_err_1438_none {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = vecNoneNicheWord)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1438#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        SpqrErrWitness rb.x26 rb.x24 rb.x27 err ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x21 := vecNoneNicheWord } := by
    cases rb; subst hsp hx19 hx21; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x143c
  sym_branch hbr
  refine jump_join
    (exec_err_20b8 m rb0 _ pbPtr sretPtr pb err physAvail slotsAvail physNeed slotsNeed subSN pa sa
      hcode hsp0 hsp980 hsret herr ?_ rfl rfl hpa hsa)
    (by sep_perm)
  exact csStatesFrame_step hcsF _

theorem arm9_err_1438_some {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr bufPtr : BitVec 64)
    (cap : Nat) (vecs : List (List (BitVec 8))) (pb : V1State) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hsub : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hle : vecs.length ≤ cap) (hcap24 : cap * 24 < 2 ^ 63)
    (hbuf_ne : bufPtr ≠ 0#64) (hbuf_al : bufPtr.toNat % 8 = 0)
    (hbuf_bnd : bufPtr.toNat + cap * 24 ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = bufPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 cap) (hx22 : rb.x22 = BitVec.ofNat 64 vecs.length)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1438#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        SpqrErrWitness rb.x26 rb.x24 rb.x27 err ∗
        (if cap = 0 then emp
         else SpqrByteVecSliceOwn m.Block bufPtr .full vecs ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
           m.Block bufPtr (cap * 24)) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have hcap63 : cap < 2 ^ 63 := by omega
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := bufPtr,
        x21 := BitVec.ofNat 64 cap, x22 := BitVec.ofNat 64 vecs.length } := by
    cases rb; subst hsp hx19 hx20 hx21 hx22; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x143c
  sym_branch hbr
  · exact False.elim (ofNat64_ne_nicheMinus1 hcap63 ((cmn_minus1_beq_iff _).mp hbr))
  · refine jump_join
      (arm9_drop_dec_pts_1440 deps rb0 _ pbPtr sretPtr bufPtr cap vecs pb err
        physAvail slotsAvail physNeed slotsNeed subSN pa sa
        hpl hcode hsp0 hsp980 hsret hsub herr hle hcap24 hbuf_ne hbuf_al hbuf_bnd
        ?_ rfl rfl rfl rfl rfl hpa hsa)
      (by sep_perm)
    exact csStatesFrame_step hcsF _

private theorem with_cur_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : (rbCur : MachineRegs) → rbCur = rb → Reaches onExit pc (ctx ∗ regsOwn rbCur ∗ P) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  hk rb rfl

/-! ## 3. `0x0afc..0x0b5c`: Post-`Ct1Sent::from_pb` When `v.receivingEk = none` -/

theorem arm9_bupd_err_910 (sp0 w0 w1 w2 : BitVec 64) (tail96 : List (BitVec 8))
    (htail96 : tail96.length = 96) :
    (ptsToUninit sp0 0x70 ∗
      ptsTo (sp0 + 0x70#64) .full (leBytes64 w2) ∗
      ptsToUninit (sp0 + 0x78#64) 0x6f8 ∗
      ptsToU64 (sp0 + 0x770#64) .full vecNoneNicheWord ∗
      ptsToU64 (sp0 + 0x778#64) .full w0 ∗
      ptsToU64 (sp0 + 0x780#64) .full w1 ∗
      ptsToU64 (sp0 + 0x788#64) .full w2 ∗
      ptsTo (sp0 + 0x790#64) .full tail96 ∗
      ptsToUninit (sp0 + 0x7f0#64) 0x120) ⊢ |==> ptsToUninit sp0 0x910 := by
  have p790 := bupd_uninit_pair (sp0 + 0x790#64) 96 0x120 0x180
    (bupd_uninit_pts _ tail96 96 htail96)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      Carbon.bupd_intro (ptsToUninit (sp0 + 0x7f0#64) 0x120))
  have p788 := bupd_uninit_pair (sp0 + 0x788#64) 8 0x180 0x188
    (bupd_uninit_u64 _ w2) (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p790)
  have p780 := bupd_uninit_pair (sp0 + 0x780#64) 8 0x188 0x190
    (bupd_uninit_u64 _ w1) (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p788)
  have p778 := bupd_uninit_pair (sp0 + 0x778#64) 8 0x190 0x198
    (bupd_uninit_u64 _ w0) (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p780)
  have p770 := bupd_uninit_pair (sp0 + 0x770#64) 8 0x198 0x1a0
    (bupd_uninit_u64 _ vecNoneNicheWord)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p778)
  have p78 := bupd_uninit_pair (sp0 + 0x78#64) 0x6f8 0x1a0 0x898
    (Carbon.bupd_intro _) (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p770)
  have p70 := bupd_uninit_pair (sp0 + 0x70#64) 8 0x898 0x8a0
    (bupd_uninit_pts _ (leBytes64 w2) 8 rfl)
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p78)
  exact bupd_uninit_pair sp0 0x70 0x8a0 0x910 (Carbon.bupd_intro _) p70

private theorem arm9_bupd_ok_none_898 (sp0 ptrRk ptrMk ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capRk capMk capHdr capEs capCt1 lenRk lenMk lenHdr lenEs lenCt1 : Nat) (epoch : BitVec 64) :
    (ptsToUninit (sp0 + 0x78#64) 0x88 ∗
      ptsTo (sp0 + 0x100#64) .full ((leBytes64 (BitVec.ofNat 64 lenCt1)).drop 1 ++ leBytes64 epoch) ∗
      ptsToUninit (sp0 + 0x10f#64) 0x661 ∗
      ptsToU64 (sp0 + 0x770#64) .full (BitVec.ofNat 64 capRk) ∗
      ptsToU64 (sp0 + 0x778#64) .full ptrRk ∗
      ptsToU64 (sp0 + 0x780#64) .full (BitVec.ofNat 64 lenRk) ∗
      ptsToU64 (sp0 + 0x788#64) .full (BitVec.ofNat 64 capMk) ∗
      ptsToU64 (sp0 + 0x790#64) .full ptrMk ∗
      ptsToU64 (sp0 + 0x798#64) .full (BitVec.ofNat 64 lenMk) ∗
      ptsToU64 (sp0 + 0x7a0#64) .full (BitVec.ofNat 64 capHdr) ∗
      ptsToU64 (sp0 + 0x7a8#64) .full ptrHdr ∗
      ptsToU64 (sp0 + 0x7b0#64) .full (BitVec.ofNat 64 lenHdr) ∗
      ptsToU64 (sp0 + 0x7b8#64) .full (BitVec.ofNat 64 capEs) ∗
      ptsToU64 (sp0 + 0x7c0#64) .full ptrEs ∗
      ptsToU64 (sp0 + 0x7c8#64) .full (BitVec.ofNat 64 lenEs) ∗
      ptsToU64 (sp0 + 0x7d0#64) .full (BitVec.ofNat 64 capCt1) ∗
      ptsToU64 (sp0 + 0x7d8#64) .full ptrCt1 ∗
      ptsTo (sp0 + 0x7e0#64) .full (leBytes64 (BitVec.ofNat 64 lenCt1) ++ leBytes64 epoch) ∗
      ptsToUninit (sp0 + 0x7f0#64) 0x120) ⊢ |==> ptsToUninit (sp0 + 0x78#64) 0x898 := by
  have p7e0 := bupd_uninit_pair (sp0 + 0x7e0#64) 16 0x120 0x130
    (bupd_uninit_pts _ (leBytes64 (BitVec.ofNat 64 lenCt1) ++ leBytes64 epoch) 16 (by simp))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      Carbon.bupd_intro (ptsToUninit (sp0 + 0x7f0#64) 0x120))
  have p7d8 := bupd_uninit_pair (sp0 + 0x7d8#64) 8 0x130 0x138
    (bupd_uninit_u64 _ ptrCt1) (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7e0)
  have p7d0 := bupd_uninit_pair (sp0 + 0x7d0#64) 8 0x138 0x140
    (bupd_uninit_u64 _ (BitVec.ofNat 64 capCt1))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7d8)
  have p7c8 := bupd_uninit_pair (sp0 + 0x7c8#64) 8 0x140 0x148
    (bupd_uninit_u64 _ (BitVec.ofNat 64 lenEs))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7d0)
  have p7c0 := bupd_uninit_pair (sp0 + 0x7c0#64) 8 0x148 0x150
    (bupd_uninit_u64 _ ptrEs) (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7c8)
  have p7b8 := bupd_uninit_pair (sp0 + 0x7b8#64) 8 0x150 0x158
    (bupd_uninit_u64 _ (BitVec.ofNat 64 capEs))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7c0)
  have p7b0 := bupd_uninit_pair (sp0 + 0x7b0#64) 8 0x158 0x160
    (bupd_uninit_u64 _ (BitVec.ofNat 64 lenHdr))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7b8)
  have p7a8 := bupd_uninit_pair (sp0 + 0x7a8#64) 8 0x160 0x168
    (bupd_uninit_u64 _ ptrHdr) (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7b0)
  have p7a0 := bupd_uninit_pair (sp0 + 0x7a0#64) 8 0x168 0x170
    (bupd_uninit_u64 _ (BitVec.ofNat 64 capHdr))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7a8)
  have p798 := bupd_uninit_pair (sp0 + 0x798#64) 8 0x170 0x178
    (bupd_uninit_u64 _ (BitVec.ofNat 64 lenMk))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p7a0)
  have p790 := bupd_uninit_pair (sp0 + 0x790#64) 8 0x178 0x180
    (bupd_uninit_u64 _ ptrMk) (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p798)
  have p788 := bupd_uninit_pair (sp0 + 0x788#64) 8 0x180 0x188
    (bupd_uninit_u64 _ (BitVec.ofNat 64 capMk))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p790)
  have p780 := bupd_uninit_pair (sp0 + 0x780#64) 8 0x188 0x190
    (bupd_uninit_u64 _ (BitVec.ofNat 64 lenRk))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p788)
  have p778 := bupd_uninit_pair (sp0 + 0x778#64) 8 0x190 0x198
    (bupd_uninit_u64 _ ptrRk) (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p780)
  have p770 := bupd_uninit_pair (sp0 + 0x770#64) 8 0x198 0x1a0
    (bupd_uninit_u64 _ (BitVec.ofNat 64 capRk))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p778)
  have p10f := bupd_uninit_pair (sp0 + 0x10f#64) 0x661 0x1a0 0x801
    (Carbon.bupd_intro _) (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p770)
  have p100 := bupd_uninit_pair (sp0 + 0x100#64) 15 0x801 0x810
    (bupd_uninit_pts _ ((leBytes64 (BitVec.ofNat 64 lenCt1)).drop 1 ++ leBytes64 epoch) 15 (by simp))
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p10f)
  exact bupd_uninit_pair (sp0 + 0x78#64) 0x88 0x810 0x898
    (Carbon.bupd_intro _) (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p100)

private theorem arm9_after_ct1_0afc_none_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (uc : Ct1Sent (spqrAuthApi F))
    (physAvail slotsAvail pa1 sa1 : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr_none : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = vecNoneNicheWord)
    (hx27 : rb.x27 = (rb0.sp - 0x980#64) + 0x710#64)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa1)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa1) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0afc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x770 ∗
        UnchunkedCt1SentOwn m.Block (sp0 + 0x770#64) .full uc ∗
        ptsToUninit (sp0 + 0x7f0#64) 0x120 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa1 sa1)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only []
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x19 := sretPtr,
        x21 := vecNoneNicheWord, x27 := (rb0.sp - 0x980#64) + 0x710#64 } := by
    cases rb; dsimp only at hsp hx19 hx21 hx27 ⊢
    subst hsp hx19 hx21; rw [hx27]
  conv in regsOwn _ => rw [hrb]
  dsimp only [UnchunkedCt1SentOwn, AuthenticatorOwn]
  refine Reaches.mono_pre
    (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x80 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; try exact Entails.rfl)
    (Reaches.pure_left fun _ => ?_)
  refine Reaches.mono_pre
    (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x30 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; try exact Entails.rfl)
    (Reaches.pure_left fun _ => ?_)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine open_byteVec_in m ((rb0.sp - 0x980#64) + 0x770#64) uc.auth.rootKey (by sep_frame; exact Entails.rfl)
    fun capRk ptrRk _ hrk_le hcrk63 hprk_ne hprk_bnd => ?_
  refine open_byteVec_in m ((rb0.sp - 0x980#64) + 0x788#64) uc.auth.macKey (by sep_frame; exact Entails.rfl)
    fun capMk ptrMk _ hmk_le hcmk63 hpmk_ne hpmk_bnd => ?_
  refine open_byteVec_in m ((rb0.sp - 0x980#64) + 0x7a0#64) uc.hdr (by sep_frame; exact Entails.rfl)
    fun capHdr ptrHdr _ hh_le hch63 hph_ne hph_bnd => ?_
  refine open_byteVec_in m ((rb0.sp - 0x980#64) + 0x7b8#64) uc.es (by sep_frame; exact Entails.rfl)
    fun capEs ptrEs _ hes_le hces63 hpes_ne hpes_bnd => ?_
  refine open_byteVec_in m ((rb0.sp - 0x980#64) + 0x7d0#64) uc.ct1 (by sep_frame; exact Entails.rfl)
    fun capCt1 ptrCt1 _ hct1_le hcc63 hpct1_ne hpct1_bnd => ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  set ct1Ep16 := leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch
  have hct1Ep16 : ct1Ep16.length = 16 := by simp [ct1Ep16]
  have hm_7e0 : (ptsToU64 ((rb0.sp - 0x980#64) + 0x7e0#64) .full (BitVec.ofNat 64 uc.ct1.length) ∗
      ptsToU64 ((rb0.sp - 0x980#64) + 0x7e8#64) .full uc.epoch) =
      ptsTo ((rb0.sp - 0x980#64) + 0x7e0#64) .full ct1Ep16 := by
    dsimp only [ct1Ep16]; rw [ptsTo_leBytes64_pair, BitVec.add_assoc]; rfl
  refine reaches_rw_in (Entails.of_eq hm_7e0) (by sep_frame; exact Entails.rfl) ?_
  rw [ptsToUninit_add (addr := rb0.sp - 0x980#64) (m := 0x70) (n := 0x700) (by decide),
    ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x70#64) (m := 8) (n := 0x6f8) (by decide),
    ptsToUninit_add (addr := ((rb0.sp - 0x980#64) + 0x70#64) + 8#64) (m := 0x88) (n := 0x670) (by decide),
    ptsToUninit_add (addr := (((rb0.sp - 0x980#64) + 0x70#64) + 8#64) + 0x88#64) (m := 15) (n := 0x661) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0x100#64) 15 (by sep_frame; exact Entails.rfl)
    fun b100_15 hb100_15 => ?_
  refine Reaches.mono_pre (show _ ⊢ ctx ∗ regsOwn _ ∗ _ by sep_frame; exact Entails.rfl) ?_
  have h710_d1 : ((rb0.sp - 0x980#64) + 0x710#64) + 0xd1#64 = (rb0.sp - 0x980#64) + 0x7e1#64 := by
    rw [BitVec.add_assoc]; rfl
  sym_steps to 0x0b14
  sym_branch hbr_err
  · exact False.elim (ofNat64_ne_nicheMinus1 hcrk63 ((cmn_minus1_beq_iff _).mp hbr_err))
  · sym_steps to 0x0b54
    set ws100 := writeSlice b100_15 0 (leBytes64 (word64OfBytesLE (readSlice ct1Ep16 1 8) 0))
    have hws100 : ws100.length = 15 := by
      rw [Carbon.Pure.writeSlice_length (by simp [hb100_15]), hb100_15]
    sym_steps to 0x0b5c
    sym_branch hbr_none
    dsimp only [ws100, ct1Ep16]
    refine with_cur_rb fun rbCur hrbCur => ?_
    rw [writeSlice_0_then_7_of_15 b100_15 _ _ hb100_15]
    refine reaches_bupd_in
      (arm9_bupd_ok_none_898 (rb0.sp - 0x980#64) ptrRk ptrMk ptrHdr ptrEs ptrCt1
        capRk capMk capHdr capEs capCt1 uc.auth.rootKey.length uc.auth.macKey.length
        uc.hdr.length uc.es.length uc.ct1.length uc.epoch)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (reclaim_ite_buf m ptrRk uc.auth.rootKey capRk hrk_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (reclaim_ite_buf m ptrMk uc.auth.macKey capMk hmk_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (reclaim_ite_buf m ptrHdr uc.hdr capHdr hh_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (reclaim_ite_buf m ptrEs uc.es capEs hes_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (reclaim_ite_buf m ptrCt1 uc.ct1 capCt1 hct1_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
    have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
    have hcsCur : CsStatesFrame rb0 rbCur := by subst hrbCur; exact csStatesFrame_step hcsF _
    exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_perm)
      (arm9_err_drop_uc_1ab0 deps rb0 rbCur pbPtr sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1
        capRk capMk capHdr capEs capCt1 pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps) pa1 sa1
        hpl hcode hb.hsp0 hb.hsp980 hb.hsret_bnd hsn herr_none
        hcrk63 hprk_ne hcmk63 hpmk_ne hch63 hph_ne hces63 hpes_ne hcc63 hpct1_ne
        hcsCur (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
        (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
        (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl) hpa hsa)

theorem arm9_after_ct1_0afc_none {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (u : V1State.Unchunked.Ct1Sent)
    (physAvail slotsAvail pa1 sa1 : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr_ct1 : ∀ err, Ct1Sent.from_pb (spqrAuthApi F) u = .error (.err err) →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (herr_none : ∀ uc, Ct1Sent.from_pb (spqrAuthApi F) u = .ok uc →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = vecNoneNicheWord)
    (hx27 : rb.x27 = (rb0.sp - 0x980#64) + 0x710#64)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa1)
    (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa1) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0afc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x770 ∗
        Ct1SentResultOwn (F := F) m.Block (sp0 + 0x770#64) .full (Ct1Sent.from_pb (spqrAuthApi F) u) ∗
        ptsToUninit (sp0 + 0x7f0#64) 0x120 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa1 sa1)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only []
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x19 := sretPtr,
        x21 := vecNoneNicheWord, x27 := (rb0.sp - 0x980#64) + 0x710#64 } := by
    cases rb; dsimp only at hsp hx19 hx21 hx27 ⊢
    subst hsp hx19 hx21; rw [hx27]
  conv in regsOwn _ => rw [hrb]
  rcases hres : Ct1Sent.from_pb (spqrAuthApi F) u with ⟨err | p⟩ | uc
  · dsimp only [Ct1SentResultOwn]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun tail96 => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x80 ≤ 2 ^ 64 ∧ tail96.length = 96⌝ ∗ _ by
        sep_frame; try exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, htail96⟩ => ?_)
    refine Reaches.mono_pre (show _ ⊢ ctx ∗ regsOwn _ ∗ _ by sep_frame; exact Entails.rfl) ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine open_spqrErr_3u64_in ((rb0.sp - 0x980#64) + 0x778#64) err (by sep_frame; exact Entails.rfl)
      fun w0 w1 w2 => ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [ptsToUninit_add (addr := rb0.sp - 0x980#64) (m := 0x70) (n := 0x700) (by decide),
      ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x70#64) (m := 8) (n := 0x6f8) (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sym_steps to 0x0b14
    sym_branch hbr
    sym_steps to 0x1438
    refine with_cur_rb fun rbCur hrbCur => ?_
    refine reaches_bupd_in (arm9_bupd_err_910 (rb0.sp - 0x980#64) w0 w1 w2 tail96 htail96)
      (by sep_frame; exact Entails.rfl) ?_
    have hcsCur : CsStatesFrame rb0 rbCur := by subst hrbCur; exact csStatesFrame_step hcsF _
    exact Reaches.mono_pre (by subst hrbCur; dsimp only []; sep_perm)
      (arm9_err_1438_none rb0 rbCur pbPtr sretPtr pb err physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps) pa1 sa1
        hcode hb.hsp0 hb.hsp980 hb.hsret_bnd (herr_ct1 err hres)
        hcsCur (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl) hpa hsa)
  · dsimp only [Ct1SentResultOwn]
    exact Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) (by sep_frame)
      (Reaches.pure_left False.elim)
  · dsimp only [Ct1SentResultOwn]
    exact arm9_after_ct1_0afc_none_ok deps rb0 _ pbPtr sretPtr pb uc physAvail slotsAvail pa1 sa1
      hpl hcode hb (herr_none uc hres) (csStatesFrame_step hcsF _) rfl rfl rfl rfl hpa hsa

theorem ptsNeeded_eq_576_of_beq {w : BitVec 32}
    (h : ((w.zeroExtend 64).truncate 32 == 0x240#32) = true) :
    w.toNat = 576 := by
  have htr : (w.zeroExtend 64).truncate 32 = w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [htr] at h
  have hw := eq_of_beq h
  subst hw; rfl

theorem ptsNeeded_ne_576_of_beq_false {w : BitVec 32}
    (h : ((w.zeroExtend 64).truncate 32 == 0x240#32) = false) :
    w.toNat ≠ 576 := by
  have htr : (w.zeroExtend 64).truncate 32 = w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [htr] at h
  intro hn
  have hw : w = 0x240#32 := BitVec.eq_of_toNat_eq hn
  subst hw; simp at h

theorem arm9_merge_588_600 (sp0 : BitVec 64) (b588_24 mid120 : List (BitVec 8))
    (hb588 : b588_24.length = 24) (hmid : mid120.length = 120) :
    (ptsTo (sp0 + 0x588#64) .full
      (writeSlice (writeSlice (writeSlice b588_24 0 [mid120.getD 0 0#8]) 1
          (leBytes128 (word128OfBytesLE (readSlice mid120 1 16) 0))) 16
        (leBytes64 (word64OfBytesLE (readSlice mid120 16 8) 0))) ∗
      ptsTo (sp0 + 0x5a0#64) .full (leBytes128 (word128OfBytesLE (readSlice mid120 24 16) 0)) ∗
      ptsTo (sp0 + 0x5b0#64) .full (leBytes128 (word128OfBytesLE (readSlice mid120 40 16) 0)) ∗
      ptsTo (sp0 + 0x5c0#64) .full (leBytes128 (word128OfBytesLE (readSlice mid120 56 16) 0)) ∗
      ptsTo (sp0 + 0x5d0#64) .full (leBytes128 (word128OfBytesLE (readSlice mid120 72 16) 0)) ∗
      ptsTo (sp0 + 0x5e0#64) .full (leBytes128 (word128OfBytesLE (readSlice mid120 88 16) 0)) ∗
      ptsTo (sp0 + 0x5f0#64) .full (leBytes128 (word128OfBytesLE (readSlice mid120 104 16) 0))) =
      ptsTo (sp0 + 0x588#64) .full mid120 := by
  rw [writeSlice_b0_q1_x16_of_24 b588_24 mid120 hb588 (by omega),
    show mid120.take 24 = readSlice mid120 0 24 by unfold readSlice; rw [List.drop_zero],
    leBytes128_word128_readSlice16 mid120 24 (by omega),
    leBytes128_word128_readSlice16 mid120 40 (by omega),
    leBytes128_word128_readSlice16 mid120 56 (by omega),
    leBytes128_word128_readSlice16 mid120 72 (by omega),
    leBytes128_word128_readSlice16 mid120 88 (by omega),
    leBytes128_word128_readSlice16 mid120 104 (by omega)]
  have hlen : ∀ o n, o + n ≤ 120 → (readSlice mid120 o n).length = n := fun o n h =>
    readSlice_length (by omega)
  have mstep : ∀ (o1 o2 a1 a2 n1 n2 : Nat) (_ : o1 + n1 = o2) (_ : a1 + n1 = a2) (_ : a2 + n2 ≤ 120),
      (ptsTo (sp0 + BitVec.ofNat 64 o1) .full (readSlice mid120 a1 n1) ∗
        ptsTo (sp0 + BitVec.ofNat 64 o2) .full (readSlice mid120 a2 n2)) =
        ptsTo (sp0 + BitVec.ofNat 64 o1) .full (readSlice mid120 a1 (n1 + n2)) := by
    intro o1 o2 a1 a2 n1 n2 ho ha hb
    subst ha
    have hp := ptsTo_append (addr := sp0 + BitVec.ofNat 64 o1) (dq := .full)
      (bs1 := readSlice mid120 a1 n1) (bs2 := readSlice mid120 (a1 + n1) n2)
      (by rw [hlen a1 n1 (by omega), hlen (a1 + n1) n2 (by omega)]; omega)
    rw [hlen a1 n1 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, ho,
      readSlice_adj_append mid120 a1 n1 n2 (by omega)] at hp
    exact hp.symm
  rw [mstep 0x5e0 0x5f0 88 104 16 16 rfl rfl (by decide),
    mstep 0x5d0 0x5e0 72 88 16 32 rfl rfl (by decide),
    mstep 0x5c0 0x5d0 56 72 16 48 rfl rfl (by decide),
    mstep 0x5b0 0x5c0 40 56 16 64 rfl rfl (by decide),
    mstep 0x5a0 0x5b0 24 40 16 80 rfl rfl (by decide),
    mstep 0x588 0x5a0 0 24 24 96 rfl rfl (by decide),
    show readSlice mid120 0 120 = mid120 by
      unfold readSlice; rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hmid)]]

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm9e
