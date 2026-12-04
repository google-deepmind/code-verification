/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm4a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbPack
import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc
import VerifiedLibraries.RustStd

/-!
# SPQR v1.6.0 `States::from_pb` Arm 4 Post-`PolyDecoder` Staging (`StatesFromPbArm4b`)

Proves `0x1a08..0x1aac` / `0x2000..0x204c` drops, `pack_arm4_ok`, and `0x0968..0x0a98` (`arm4OkAtom`)
staging for Arm 4 in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm4b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU8 ptsToU64
  ptsToUninit regsOwn StackBelow Reaches emp_sepConj sepConj_assoc sepExists_intro sepExists_elim
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono_left sepConj_mono_right bupd_intro ptsTo_append ptsTo_uninit_of_full ptsToUninit_add)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (V1State States PolyDecoder PolynomialError spqrPolyApi spqrAuthApi)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSentCt1Received)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn PolyDecoderOwn AuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedEkSentCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn
  StatesOwn StatesResultOwn polyErrTagByte PolyDecoderFromPbOutOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbPlacement
  SpqrStatesFromPbDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  ofNat64_ne_nicheMinus1 add_ofNat_bound leBytes64_length leBytes128_pair64 ptsTo_leBytes64_pair pack_byteVec_hdr)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (jump_join cbz_zero_of_lt cbz_ne_zero cbnz_ne_zero
  cbnz_zero_of_lt cmn_minus1_beq_iff pure_sepConj_eq_exists reaches_bupd_in reaches_rw_in forget_u64 pack_auth_hdrs)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt shiftStatesAt_addr)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (CsStatesFrame StatesCalleeSavedSlots StatesPostGoal
  csStatesFrame_step csStatesFrame_after_call)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (leBytes64_word64_readSlice8 leBytes128_word128_readSlice16
  readSlice_adj_append SretBelow230 SretBelow378 SretWritten OkStageOwn OkStageGaps exec_ok_26d0)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (sretBytes090_190 sretBytes090_190_len
  merge_sret_090_190 pack_tail_200 pack_polyDecoder_u64Done)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (PolyDecCoreHeap unpack_polyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm4a (arm4OkAtom codeAtomLoaded_arm4Ok merge_off bupd_seq
  bupd_join_zero mat_bytes_in mat_u64_in ws_overlap_8 truncate8_word64_cons word64_readSlice_at
  reassemble_1_4_2_1 UcParts exec_err_2048 exec_drop_ct1_1a98)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

theorem split_uninit_off (base : BitVec 64) (off m n mn : Nat) (hmn : m + n = mn := by decide) (h64 : m + n ≤ 2 ^ 64 := by decide) :
    ptsToUninit (base + BitVec.ofNat 64 off) mn = (ptsToUninit (base + BitVec.ofNat 64 off) m ∗ ptsToUninit (base + BitVec.ofNat 64 (off + m)) n) := by
  subst hmn; rw [ptsToUninit_add h64, BitVec.add_assoc, BitVec.ofNat_add]
theorem bupd_join_off (sp0 : BitVec 64) {P Q : SepProp} (o n1 n2 o2 n : Nat)
    (hp : P ⊢ |==> ptsToUninit (sp0 + BitVec.ofNat 64 o) n1) (hq : Q ⊢ |==> ptsToUninit (sp0 + BitVec.ofNat 64 o2) n2)
    (ho : o + n1 = o2 := by decide) (hn : n1 + n2 = n := by decide) (h64 : n ≤ 2 ^ 64 := by decide) :
    (P ∗ Q) ⊢ |==> ptsToUninit (sp0 + BitVec.ofNat 64 o) n := by
  subst ho; refine bupd_join_zero (sp0 + BitVec.ofNat 64 o) n1 n2 n hp ?_ hn h64; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hq
theorem u0 (sp0 : BitVec 64) (o n : Nat) : ptsToUninit (sp0 + BitVec.ofNat 64 o) n ⊢ |==> ptsToUninit (sp0 + BitVec.ofNat 64 o) n := bupd_intro _
theorem f8 (sp0 : BitVec 64) (o : Nat) (w : BitVec 64) : ptsToU64 (sp0 + BitVec.ofNat 64 o) .full w ⊢ |==> ptsToUninit (sp0 + BitVec.ofNat 64 o) 8 := forget_u64 _ w
private theorem singleton_getD_readSlice1 (bs : List (BitVec 8)) (off : Nat) (h : off + 1 ≤ bs.length) :
    [(readSlice bs off 1).getD 0 0#8] = readSlice bs off 1 := by
  have hlen : (readSlice bs off 1).length = 1 := readSlice_length h
  rcases hr : readSlice bs off 1 with _ | ⟨c, _ | _⟩ <;> simp [hr] at hlen ⊢
section Arm4Stage
variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
/-! ## 1. `0x1a08` & `0x2000` `EkSentCt1Received` Drop Paths & `pack_arm4_ok` -/
private theorem exec_drop_uc_1a78 (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb : MachineRegs)
    (pbPtr sretPtr : BitVec 64) (uc : EkSentCt1Received (spqrAuthApi F)) (up : UcParts m uc) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat) (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hsub : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx0 : rb.x0 = up.bufDk) (hx1 : rb.x1 = BitVec.ofNat 64 up.capDk)
    (hx10 : rb.x10 = BitVec.ofNat 64 up.capCt1) (hx11 : rb.x11 = up.bufCt1)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1a78#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
        (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
        (ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗ ptsToUninit pbPtr 0xe0) ∗
        m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have _hv3 := hpl.ven_states_from_pb 0x1a88 (by decide); have _ := up.dk_ne
  have hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp980)]; change (rb0.sp.toNat - 0x980) % 16 = 0; omega
  set F_rest := ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
    ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗ ptsToUninit pbPtr 0xe0
  suffices h1a94 : ∀ rb3 : MachineRegs, CsStatesFrame rb0 rb3 → rb3.sp = rb0.sp - 0x980#64 →
      rb3.x19 = sretPtr → rb3.x10 = BitVec.ofNat 64 up.capCt1 → rb3.x11 = up.bufCt1 →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1a94#64)
        (ctx ∗ regsOwn rb3 ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
          (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗ F_rest ∗ m.Heap pa sa)
        (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) by
    have hrb2 : rb =
        { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x0 := up.bufDk,
                  x1 := BitVec.ofNat 64 up.capDk, x10 := BitVec.ofNat 64 up.capCt1, x11 := up.bufCt1 } := by
      cases rb; subst hsp hx19 hx0 hx1 hx10 hx11; rfl
    conv in regsOwn _ => rw [hrb2]
    sym_steps to 0x1a78; sym_branch hbr
    · have h0 := cbz_zero_of_lt up.dk63 hbr; simp only [h0, ↓reduceIte, emp_sepConj]
      exact jump_join (h1a94 _ (csStatesFrame_step hcsF _) rfl rfl rfl rfl) (by sep_perm)
    · have hne := cbz_ne_zero hbr; simp only [hne, ↓reduceIte]
      sym_steps to 0x1a88; sym_call (dealloc_no_refund_ok deps up.bufDk up.capDk pa sa)
      have hcs_d := ‹CalleeSavedPreserved _ _›; sym_steps to 0x1a94
      exact jump_join (h1a94 _ (csStatesFrame_step (csStatesFrame_after_call hcsF hcs_d) _) rfl rfl rfl rfl) (by sep_perm)
  intro rb3 hcs3 hsp3 hx19_3 hx10_3 hx11_3
  have hrb3 : rb3 = { rb3 with sp := rb0.sp - 0x980#64, x19 := sretPtr, x10 := BitVec.ofNat 64 up.capCt1, x11 := up.bufCt1 } := by
    cases rb3; subst hsp3 hx19_3 hx10_3 hx11_3; rfl
  conv in regsOwn _ => rw [hrb3]
  sym_steps to 0x1a94; sym_branch hbr
  · have h0 := cbz_zero_of_lt up.ct63 hbr; simp only [h0, ↓reduceIte, emp_sepConj]; dsimp only [F_rest]
    exact jump_join (exec_err_2048 m rb0 _ pbPtr sretPtr pb physAvail slotsAvail
      physNeed slotsNeed subSN pa sa hcode hsp0 hsp980 hsret herr (csStatesFrame_step hcs3 _) rfl rfl hpa hsa) (by sep_perm)
  · have hne := cbz_ne_zero hbr; simp only [hne, ↓reduceIte]; dsimp only [F_rest]
    exact jump_join (exec_drop_ct1_1a98 deps rb0 _ pbPtr sretPtr up.bufCt1 up.capCt1 pb physAvail slotsAvail
      physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret hsub up.ct_ne herr (csStatesFrame_step hcs3 _) rfl rfl rfl rfl hpa hsa) (by sep_perm)

private theorem exec_drop_uc_1a44 (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb1 : MachineRegs)
    (pbPtr sretPtr : BitVec 64) (uc : EkSentCt1Received (spqrAuthApi F)) (up : UcParts m uc) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat) (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hsub : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcs1 : CsStatesFrame rb0 rb1) (hsp1 : rb1.sp = rb0.sp - 0x980#64) (hx19_1 : rb1.x19 = sretPtr)
    (hx0_1 : rb1.x0 = up.bufDk) (hx1_1 : rb1.x1 = BitVec.ofNat 64 up.capDk) (hx8_1 : rb1.x8 = up.bufOmk)
    (hx10_1 : rb1.x10 = BitVec.ofNat 64 up.capCt1) (hx11_1 : rb1.x11 = up.bufCt1) (hx24_1 : rb1.x24 = BitVec.ofNat 64 up.capOmk)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1a44#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗
        (if up.capOmk = 0 then emp else ptsToUninit up.bufOmk up.capOmk ∗ m.Block up.bufOmk up.capOmk) ∗
        (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
        (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
        (ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗ ptsToUninit pbPtr 0xe0) ∗
        m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have _hv2 := hpl.ven_states_from_pb 0x1a64 (by decide); have _ := up.omk_ne
  have hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp980)]; change (rb0.sp.toNat - 0x980) % 16 = 0; omega
  have hrb1 : rb1 =
      { rb1 with sp := rb0.sp - 0x980#64, x19 := sretPtr, x0 := up.bufDk, x1 := BitVec.ofNat 64 up.capDk,
                 x8 := up.bufOmk, x10 := BitVec.ofNat 64 up.capCt1, x11 := up.bufCt1, x24 := BitVec.ofNat 64 up.capOmk } := by
    cases rb1; subst hsp1 hx19_1 hx0_1 hx1_1 hx8_1 hx10_1 hx11_1 hx24_1; rfl
  conv in regsOwn _ => rw [hrb1]
  sym_steps to 0x1a44; sym_branch hbr
  · have h0 := cbz_zero_of_lt up.omk63 hbr; simp only [h0, ↓reduceIte, emp_sepConj]
    refine jump_join (exec_drop_uc_1a78 deps rb0 _ pbPtr sretPtr uc up pb physAvail slotsAvail
      physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret hsub herr ?_ rfl rfl rfl rfl rfl rfl hpa hsa) (by sep_perm)
    exact csStatesFrame_step hcs1 _
  · have hne := cbz_ne_zero hbr; simp only [hne, ↓reduceIte]
    sym_steps to 0x1a64; sym_call (dealloc_no_refund_ok deps up.bufOmk up.capOmk pa sa)
    have hcs_d := ‹CalleeSavedPreserved _ _›; sym_steps to 0x1a78
    exact jump_join (exec_drop_uc_1a78 deps rb0 _ pbPtr sretPtr uc up pb physAvail slotsAvail
      physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret hsub herr
      (csStatesFrame_step (csStatesFrame_after_call hcs1 hcs_d) _) rfl rfl rfl rfl rfl rfl hpa hsa) (by sep_perm)

theorem exec_drop_uc_1a08 (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb : MachineRegs)
    (pbPtr sretPtr : BitVec 64) (uc : EkSentCt1Received (spqrAuthApi F)) (up : UcParts m uc) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat) (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hsub : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx0 : rb.x0 = up.bufDk) (hx1 : rb.x1 = BitVec.ofNat 64 up.capDk)
    (hx8 : rb.x8 = up.bufOmk) (hx9 : rb.x9 = BitVec.ofNat 64 up.capOrk)
    (hx10 : rb.x10 = BitVec.ofNat 64 up.capCt1) (hx11 : rb.x11 = up.bufCt1)
    (hx24 : rb.x24 = BitVec.ofNat 64 up.capOmk) (hx26 : rb.x26 = up.bufOrk)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1a08#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗ up.liveHeaps ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  have _hv1 := hpl.ven_states_from_pb 0x1a2c (by decide); have _ := up.ork_ne
  have hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp980)]; change (rb0.sp.toNat - 0x980) % 16 = 0; omega
  refine reaches_bupd_in up.reclaimHeaps (by sep_frame; exact Entails.rfl) ?_; dsimp only [UcParts.dropHeaps]
  have hrb : rb =
      { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x0 := up.bufDk, x1 := BitVec.ofNat 64 up.capDk,
                x8 := up.bufOmk, x9 := BitVec.ofNat 64 up.capOrk, x10 := BitVec.ofNat 64 up.capCt1,
                x11 := up.bufCt1, x24 := BitVec.ofNat 64 up.capOmk, x26 := up.bufOrk } := by
    cases rb; subst hsp hx19 hx0 hx1 hx8 hx9 hx10 hx11 hx24 hx26; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1a08; sym_branch hbr
  · have h0 := cbz_zero_of_lt up.ork63 hbr; simp only [h0, ↓reduceIte, emp_sepConj]
    exact jump_join (exec_drop_uc_1a44 deps rb0 _ pbPtr sretPtr uc up pb physAvail slotsAvail physNeed slotsNeed subSN pa sa
      hpl hcode hsp0 hsp980 hsret hsub herr (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl hpa hsa) (by sep_perm)
  · have hne := cbz_ne_zero hbr; simp only [hne, ↓reduceIte]
    sym_steps to 0x1a2c; sym_call (dealloc_no_refund_ok deps up.bufOrk up.capOrk pa sa)
    have hcs_d := ‹CalleeSavedPreserved _ _›; sym_steps to 0x1a44
    exact jump_join (exec_drop_uc_1a44 deps rb0 _ pbPtr sretPtr uc up pb physAvail slotsAvail physNeed slotsNeed subSN pa sa
      hpl hcode hsp0 hsp980 hsret hsub herr (csStatesFrame_step (csStatesFrame_after_call hcsF hcs_d) _)
      rfl rfl rfl rfl rfl rfl rfl rfl hpa hsa) (by sep_perm)

@[expose] def Arm4SpillOwn (m : MallocngIface onExit pl) (sp0 : BitVec 64)
    (uc : EkSentCt1Received (spqrAuthApi F)) (up : UcParts m uc) (v30 : BitVec 128) : SepProp :=
  let wCt := BitVec.ofNat 64 uc.ct1.length
  ptsToUninit sp0 0x30 ∗ ptsTo (sp0 + 0x30#64) .full (leBytes128 v30) ∗ ptsToUninit (sp0 + 0x40#64) 8 ∗
  ptsToU64 (sp0 + 0x48#64) .full (BitVec.ofNat 64 uc.auth.macKey.length) ∗
  ptsTo (sp0 + 0x50#64) .full (leBytes64 (BitVec.zeroExtend 64 (wCt.truncate 8)) ++ leBytes64 up.bufCt1) ∗
  ptsToUninit (sp0 + 0x60#64) 8 ∗ ptsToU64 (sp0 + 0x68#64) .full (BitVec.ofNat 64 up.capOrk) ∗ ptsToUninit (sp0 + 0x70#64) 0x10 ∗
  ptsTo (sp0 + 0x80#64) .full (leBytes64 (BitVec.ofNat 64 up.capCt1) ++ leBytes64 (BitVec.ofNat 64 uc.dk.length)) ∗
  ptsToUninit (sp0 + 0x90#64) 8 ∗ ptsToU64 (sp0 + 0x98#64) .full up.bufDk ∗ ptsToUninit (sp0 + 0xa0#64) 0x10 ∗
  ptsToU64 (sp0 + 0xb0#64) .full up.bufOmk ∗ ptsToUninit (sp0 + 0xb8#64) 0x28 ∗
  ptsToU64 (sp0 + 0xe0#64) .full (BitVec.ofNat 64 up.capDk) ∗ ptsToUninit (sp0 + 0xe8#64) 0x10 ∗
  ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 uc.auth.rootKey.length) ∗
  ptsToUninit (sp0 + 0x100#64) 0x290 ∗ ptsToUninit (sp0 + 0x390#64) 0x3e0

private def Arm4DropSlots (sp0 : BitVec 64) {F : ShaCompress} {uc : EkSentCt1Received (spqrAuthApi F)} (up : UcParts m uc) : SepProp :=
  ptsToUninit sp0 0x58 ∗ ptsToU64 (sp0 + 0x58#64) .full up.bufCt1 ∗ ptsToUninit (sp0 + 0x60#64) 8 ∗
  ptsToU64 (sp0 + 0x68#64) .full (BitVec.ofNat 64 up.capOrk) ∗ ptsToUninit (sp0 + 0x70#64) 0x10 ∗
  ptsToU64 (sp0 + 0x80#64) .full (BitVec.ofNat 64 up.capCt1) ∗ ptsToUninit (sp0 + 0x88#64) 0x10 ∗
  ptsToU64 (sp0 + 0x98#64) .full up.bufDk ∗ ptsToUninit (sp0 + 0xa0#64) 0x10 ∗
  ptsToU64 (sp0 + 0xb0#64) .full up.bufOmk ∗ ptsToUninit (sp0 + 0xb8#64) 0x28 ∗
  ptsToU64 (sp0 + 0xe0#64) .full (BitVec.ofNat 64 up.capDk) ∗ ptsToUninit (sp0 + 0xe8#64) 0x828

omit [SepPersistent ctx] in
private theorem reclaim_spill_to_dropSlots (sp0 : BitVec 64) (uc : EkSentCt1Received (spqrAuthApi F))
    (up : UcParts m uc) (v30 : BitVec 128) :
    (Arm4SpillOwn m sp0 uc up v30 ∗ ptsToUninit (sp0 + 0x770#64) 0x1a0) ⊢ |==> Arm4DropSlots sp0 up := by
  dsimp only [Arm4SpillOwn, Arm4DropSlots]; have u := bupd_intro
  rw [ptsTo_leBytes64_pair (sp0 + 0x50#64), ptsTo_leBytes64_pair (sp0 + 0x80#64)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hb30 : ptsTo (sp0 + 0x30#64) .full (leBytes128 v30) ⊢ |==> ptsToUninit (sp0 + 0x30#64) 16 := by
    simpa [leBytes128] using ptsTo_uninit_of_full (sp0 + 0x30#64) (leBytes128 v30)
  have h58 := bupd_join_zero sp0 0x30 0x28 0x58 (bupd_intro (ptsToUninit sp0 0x30))
    (bupd_join_off sp0 0x30 16 0x18 0x40 0x28 hb30 (bupd_join_off sp0 0x40 8 0x10 0x48 0x18 (u0 sp0 0x40 8)
      (bupd_join_off sp0 0x48 8 8 0x50 0x10 (f8 sp0 0x48 (BitVec.ofNat 64 uc.auth.macKey.length))
        (f8 sp0 0x50 (BitVec.zeroExtend 64 ((BitVec.ofNat 64 uc.ct1.length).truncate 8))))))
  have h88 := bupd_join_off sp0 0x88 8 8 0x90 0x10 (f8 sp0 0x88 (BitVec.ofNat 64 uc.dk.length)) (u0 sp0 0x90 8)
  have he8 := bupd_join_off sp0 0xe8 0x10 0x818 0xf8 0x828 (u0 sp0 0xe8 0x10)
    (bupd_join_off sp0 0xf8 8 0x810 0x100 0x818 (f8 sp0 0xf8 (BitVec.ofNat 64 uc.auth.rootKey.length))
      (bupd_join_off sp0 0x100 0x290 0x580 0x390 0x810 (u0 sp0 0x100 0x290)
        (bupd_join_off sp0 0x390 0x3e0 0x1a0 0x770 0x580 (u0 sp0 0x390 0x3e0) (u0 sp0 0x770 0x1a0))))
  exact Entails.trans (by sep_perm)
    (bupd_seq h58 (bupd_seq (u _) (bupd_seq (u _) (bupd_seq (u _) (bupd_seq (u _) (bupd_seq (u _)
      (bupd_seq h88 (bupd_seq (u _) (bupd_seq (u _) (bupd_seq (u _) (bupd_seq (u _) (bupd_seq (u _) he8))))))))))))

omit [SepPersistent ctx] in
private theorem reclaim_dropSlots_910 (sp0 : BitVec 64) {uc : EkSentCt1Received (spqrAuthApi F)}
    (up : UcParts m uc) : Arm4DropSlots sp0 up ⊢ |==> ptsToUninit sp0 0x910 := by
  dsimp only [Arm4DropSlots]
  have h_b0 := bupd_join_off sp0 0xb0 8 0x858 0xb8 0x860 (f8 sp0 0xb0 up.bufOmk)
    (bupd_join_off sp0 0xb8 0x28 0x830 0xe0 0x858 (u0 sp0 0xb8 0x28)
      (bupd_join_off sp0 0xe0 8 0x828 0xe8 0x830 (f8 sp0 0xe0 (BitVec.ofNat 64 up.capDk)) (u0 sp0 0xe8 0x828)))
  have h_80 := bupd_join_off sp0 0x80 8 0x888 0x88 0x890 (f8 sp0 0x80 (BitVec.ofNat 64 up.capCt1))
    (bupd_join_off sp0 0x88 0x10 0x878 0x98 0x888 (u0 sp0 0x88 0x10)
      (bupd_join_off sp0 0x98 8 0x870 0xa0 0x878 (f8 sp0 0x98 up.bufDk) (bupd_join_off sp0 0xa0 0x10 0x860 0xb0 0x870 (u0 sp0 0xa0 0x10) h_b0)))
  exact bupd_join_zero sp0 0x58 0x8b8 0x910 (bupd_intro _)
    (bupd_join_off sp0 0x58 8 0x8b0 0x60 0x8b8 (f8 sp0 0x58 up.bufCt1) (bupd_join_off sp0 0x60 8 0x8a8 0x68 0x8b0 (u0 sp0 0x60 8)
      (bupd_join_off sp0 0x68 8 0x8a0 0x70 0x8a8 (f8 sp0 0x68 (BitVec.ofNat 64 up.capOrk)) (bupd_join_off sp0 0x70 0x10 0x890 0x80 0x8a0 (u0 sp0 0x70 0x10) h_80))))

private theorem exec_drop_uc_2028 (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb : MachineRegs)
    (pbPtr sretPtr : BitVec 64) (uc : EkSentCt1Received (spqrAuthApi F)) (up : UcParts m uc) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat) (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hsub : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2028#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 subSN ∗ Arm4DropSlots sp0 up ∗
        (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
        (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
        (ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗ ptsToUninit pbPtr 0xe0) ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have _hv3 := hpl.ven_states_from_pb 0x2038 (by decide); have _ := up.dk_ne
  have hsp0_16 : sp0.toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp980)]; change (rb0.sp.toNat - 0x980) % 16 = 0; omega
  set F_rest := ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗ ptsToUninit pbPtr 0xe0
  suffices h203c : ∀ rb3 : MachineRegs, CsStatesFrame rb0 rb3 → rb3.sp = sp0 → rb3.x19 = sretPtr →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x203c#64)
        (ctx ∗ regsOwn rb3 ∗ StackBelow sp0 subSN ∗ Arm4DropSlots sp0 up ∗
          (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗ F_rest ∗ m.Heap pa sa)
        (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) by
    have hrb2 : rb = { rb with sp := sp0, x19 := sretPtr } := by dsimp only [sp0] at *; cases rb; subst hsp hx19; rfl
    conv in regsOwn _ => rw [hrb2]
    dsimp only [Arm4DropSlots]; sym_steps to 0x202c; sym_branch hbr
    · have h0 := cbz_zero_of_lt up.dk63 hbr; simp only [h0, ↓reduceIte, emp_sepConj]
      exact jump_join (h203c _ (csStatesFrame_step hcsF _) rfl rfl) (by simp only [Arm4DropSlots, F_rest, h0]; sep_perm)
    · have hne := cbz_ne_zero hbr; simp only [hne, ↓reduceIte]
      sym_steps to 0x2038; sym_call (dealloc_no_refund_ok deps up.bufDk up.capDk pa sa)
      exact jump_join (h203c _ (csStatesFrame_after_call hcsF ‹CalleeSavedPreserved _ _›) rfl rfl) (by dsimp only [Arm4DropSlots, F_rest]; sep_perm)
  intro rb3 hcs3 hsp3 hx19_3
  have hrb3 : rb3 = { rb3 with sp := sp0, x19 := sretPtr } := by dsimp only [sp0] at *; cases rb3; subst hsp3 hx19_3; rfl
  conv in regsOwn _ => rw [hrb3]
  dsimp only [Arm4DropSlots]; sym_steps to 0x2044
  refine reaches_bupd_in (reclaim_dropSlots_910 sp0 up) (by dsimp only [Arm4DropSlots]; sep_frame; exact Entails.rfl) ?_
  dsimp only [F_rest, sp0]; sym_branch hbr
  · have hne := cbnz_ne_zero hbr; simp only [hne, ↓reduceIte]
    exact jump_join (exec_drop_ct1_1a98 deps rb0 _ pbPtr sretPtr up.bufCt1 up.capCt1 pb physAvail slotsAvail
      physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret hsub up.ct_ne herr (csStatesFrame_step hcs3 _) rfl rfl rfl rfl hpa hsa) (by sep_perm)
  · have h0 := cbnz_zero_of_lt up.ct63 hbr; simp only [h0, ↓reduceIte, emp_sepConj]
    exact jump_join (exec_err_2048 m rb0 _ pbPtr sretPtr pb physAvail slotsAvail
      physNeed slotsNeed subSN pa sa hcode hsp0 hsp980 hsret herr (csStatesFrame_step hcs3 _) rfl rfl hpa hsa) (by sep_perm)

private theorem exec_drop_uc_2000 (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb : MachineRegs)
    (pbPtr sretPtr : BitVec 64) (uc : EkSentCt1Received (spqrAuthApi F)) (up : UcParts m uc) (v30 : BitVec 128) (pb : V1State)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat) (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hsub : deps.deallocSN ≤ subSN)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx24 : rb.x24 = BitVec.ofNat 64 up.capOmk) (hx26 : rb.x26 = up.bufOrk)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2000#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 subSN ∗ ptsToUninit sretPtr 0x3a0 ∗
        Arm4SpillOwn m sp0 uc up v30 ∗ ptsToUninit (sp0 + 0x770#64) 0x1a0 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗ up.liveHeaps ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have _hv1 := hpl.ven_states_from_pb 0x2010 (by decide); have _hv2 := hpl.ven_states_from_pb 0x2024 (by decide)
  have _ := up.ork_ne; have _ := up.omk_ne; have hsp0_16 : sp0.toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp980)]; change (rb0.sp.toNat - 0x980) % 16 = 0; omega
  refine reaches_bupd_in up.reclaimHeaps (by sep_frame; exact Entails.rfl)
    (reaches_bupd_in (reclaim_spill_to_dropSlots sp0 uc up v30) (by sep_frame; exact Entails.rfl) ?_)
  dsimp only [UcParts.dropHeaps]; set F_rest := ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗ ptsToUninit pbPtr 0xe0
  suffices h2014 : ∀ rb1 : MachineRegs, CsStatesFrame rb0 rb1 → rb1.sp = sp0 →
      rb1.x19 = sretPtr → rb1.x24 = BitVec.ofNat 64 up.capOmk →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2014#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow sp0 subSN ∗ Arm4DropSlots sp0 up ∗
          (if up.capOmk = 0 then emp else ptsToUninit up.bufOmk up.capOmk ∗ m.Block up.bufOmk up.capOmk) ∗
          (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
          (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗ F_rest ∗ m.Heap pa sa)
        (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) by
    have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x24 := BitVec.ofNat 64 up.capOmk, x26 := up.bufOrk } := by
      dsimp only [sp0] at *; cases rb; subst hsp hx19 hx24 hx26; rfl
    conv in regsOwn _ => rw [hrb]
    dsimp only [Arm4DropSlots]; sym_steps to 0x2004; sym_branch hbr
    · have h0 := cbz_zero_of_lt up.ork63 hbr; simp only [h0, ↓reduceIte, emp_sepConj]
      exact jump_join (h2014 _ (csStatesFrame_step hcsF _) rfl rfl rfl) (by simp only [Arm4DropSlots, F_rest, h0]; sep_perm)
    · have hne := cbz_ne_zero hbr; simp only [hne, ↓reduceIte]
      sym_steps to 0x2010; sym_call (dealloc_no_refund_ok deps up.bufOrk up.capOrk pa sa)
      exact jump_join (h2014 _ (csStatesFrame_after_call hcsF ‹CalleeSavedPreserved _ _›) rfl rfl rfl) (by dsimp only [Arm4DropSlots, F_rest]; sep_perm)
  intro rb1 hcs1 hsp1 hx19_1 hx24_1
  have hrb1 : rb1 = { rb1 with sp := sp0, x19 := sretPtr, x24 := BitVec.ofNat 64 up.capOmk } := by
    dsimp only [sp0] at *; cases rb1; subst hsp1 hx19_1 hx24_1; rfl
  conv in regsOwn _ => rw [hrb1]
  dsimp only [Arm4DropSlots]; sym_steps to 0x2014; sym_branch hbr
  · have h0 := cbz_zero_of_lt up.omk63 hbr; simp only [h0, ↓reduceIte, emp_sepConj]
    exact jump_join (exec_drop_uc_2028 deps rb0 _ pbPtr sretPtr uc up pb physAvail slotsAvail
      physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret hsub herr (csStatesFrame_step hcs1 _) rfl rfl hpa hsa)
      (by dsimp only [Arm4DropSlots, F_rest, sp0]; sep_perm)
  · have hne := cbz_ne_zero hbr; simp only [hne, ↓reduceIte]
    sym_steps to 0x2024; sym_call (dealloc_no_refund_ok deps up.bufOmk up.capOmk pa sa)
    exact jump_join (exec_drop_uc_2028 deps rb0 _ pbPtr sretPtr uc up pb physAvail slotsAvail
      physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret hsub herr (csStatesFrame_after_call hcs1 ‹CalleeSavedPreserved _ _›) rfl rfl hpa hsa)
      (by dsimp only [Arm4DropSlots, F_rest, sp0]; sep_perm)

omit [SepPersistent ctx] in
private theorem pack_arm4_ok (sretPtr : BitVec 64) (rb : MachineRegs) (b94 : List (BitVec 8)) (wa8 : BitVec 64)
    (bbc : List (BitVec 8)) (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (uc : EkSentCt1Received (spqrAuthApi F)) (up : UcParts m uc) (dec : PolyDecoder) (cap0 : Nat) (mid376 : List (BitVec 8))
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28) (hmid : mid376.length = 376) (htag : rb.x20 = 6#64)
    (hork_c : rb.x18 = BitVec.ofNat 64 up.capOrk) (hork_b : rb.x9 = up.bufOrk) (hork_l : rb.x12 = BitVec.ofNat 64 uc.auth.rootKey.length)
    (homk_c : rb.x30 = BitVec.ofNat 64 up.capOmk) (homk_b : rb.x16 = up.bufOmk) (homk_l : rb.x7 = BitVec.ofNat 64 uc.auth.macKey.length)
    (hdk_c : rb.x13 = BitVec.ofNat 64 up.capDk) (hdk_b : rb.x15 = up.bufDk) (hdk_l : rb.x1 = BitVec.ofNat 64 uc.dk.length)
    (hct_c : rb.x0 = BitVec.ofNat 64 up.capCt1) (hct_b : rb.x3 = up.bufCt1)
    (hct_l : [rb.x6.truncate 8] ++ (leBytes64 rb.x28).take 7 = leBytes64 (BitVec.ofNat 64 uc.ct1.length))
    (hv3_lo : rb.simd.v3.truncate 64 = uc.epoch) (hv3_hi : (rb.simd.v3 >>> 64).truncate 64 = BitVec.ofNat 64 cap0)
    (hmid_eq : (([rb.x21.truncate 8] ++ readSlice s360 0x20 15) ++ leBytes64 rb.x4 ++ sretBytes090_190 bbc s250 s360) ++
      (leBytes64 rb.x5 ++ leBytes64 rb.x11 ++ leBytes64 wf0 ++ leBytes64 rb.x24 ++ leBytes64 w918 ++ leBytes64 rb.x10 ++
        leBytes64 wc0 ++ leBytes64 rb.x26 ++ leBytes64 rb.x22 ++ leBytes64 rb.x2 ++ leBytes64 rb.x27 ++ leBytes64 rb.x14) = mid376)
    (hptsN : wd8 = BitVec.ofNat 64 dec.ptsNeeded) (hdone : rb.x17.truncate 8 = if dec.isComplete then 1#8 else 0#8) :
    (SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376) ⊢
      StatesResultOwn (F := F) m.Block sretPtr .full (.ok (.ekSentCt1Received { uc := uc, receiving_ct2 := dec })) := by
  dsimp only [SretWritten, SretBelow378, SretBelow230, UcParts.liveHeaps]
  rw [htag, hork_c, hork_b, hork_l, homk_c, homk_b, homk_l, hdk_c, hdk_b, hdk_l, hct_c, hct_b, hct_l]
  have h60 : ptsTo (sretPtr + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 uc.ct1.length)) =
      ptsToU64 (sretPtr + 0x60#64) .full (BitVec.ofNat 64 uc.ct1.length) := rfl
  have hv3 : ptsTo (sretPtr + 0x68#64) .full (leBytes128 rb.simd.v3) =
      (ptsToU64 (sretPtr + 0x68#64) .full uc.epoch ∗ ptsToU64 (sretPtr + 0x70#64) .full (BitVec.ofNat 64 cap0)) := by
    have hv3_eq : rb.simd.v3 = BitVec.ofNat 64 cap0 ++ uc.epoch := by
      rw [← hv3_hi, ← hv3_lo]; ext i hi; rw [BitVec.getElem_append hi]
      by_cases h64 : i < 64
      · simp [h64, hi]
      · simp [h64, hi, show 64 + (i - 64) = i by omega]
    rw [hv3_eq, leBytes128_pair64, ptsTo_leBytes64_pair,
      show (sretPtr + 0x68#64) + 8#64 = sretPtr + 0x70#64 by rw [BitVec.add_assoc]; rfl]
  rw [h60, hv3]
  have hr15 : (readSlice s360 0x20 15).length = 15 := readSlice_length (by omega)
  have h90_len := sretBytes090_190_len bbc s250 s360 hs250 hs360
  set p78 := ([rb.x21.truncate 8] ++ readSlice s360 0x20 15) ++ leBytes64 rb.x4 ++ sretBytes090_190 bbc s250 s360
  set p190 := leBytes64 rb.x5 ++ leBytes64 rb.x11 ++ leBytes64 wf0 ++ leBytes64 rb.x24 ++ leBytes64 w918 ++ leBytes64 rb.x10 ++
    leBytes64 wc0 ++ leBytes64 rb.x26 ++ leBytes64 rb.x22 ++ leBytes64 rb.x2 ++ leBytes64 rb.x27 ++ leBytes64 rb.x14
  have hm78_190 : (ptsTo (sretPtr + 0x78#64) .full ([rb.x21.truncate 8] ++ readSlice s360 0x20 15) ∗
      ptsToU64 (sretPtr + 0x88#64) .full rb.x4 ∗ ptsTo (sretPtr + 0x90#64) .full ([bbc.getD 0 0#8] ++ s360.take 23) ∗
      ptsTo (sretPtr + 0xa8#64) .full (s250.drop 0x20)) = ptsTo (sretPtr + 0x78#64) .full p78 := by
    rw [merge_sret_090_190 sretPtr bbc s250 s360 hs250 hs360]
    have m1 := merge_off (base := sretPtr) (o1 := 0x78) (o2 := 0x88) (n1 := 16) (n2 := 8)
      ([rb.x21.truncate 8] ++ readSlice s360 0x20 15) (leBytes64 rb.x4) (by simp [hr15]) (leBytes64_length _)
    have m2 := merge_off (base := sretPtr) (o1 := 0x78) (o2 := 0x90) (n1 := 24) (n2 := 256)
      (([rb.x21.truncate 8] ++ readSlice s360 0x20 15) ++ leBytes64 rb.x4) (sretBytes090_190 bbc s250 s360) (by simp [hr15]) h90_len
    change (ptsTo (sretPtr + 0x78#64) .full _ ∗ ptsTo (sretPtr + 0x88#64) .full (leBytes64 rb.x4) ∗ _) = _
    rw [← sepConj_assoc, m1, m2]
  have hm190_1f0 : (ptsToU64 (sretPtr + 0x190#64) .full rb.x5 ∗ ptsToU64 (sretPtr + 0x198#64) .full rb.x11 ∗
      ptsToU64 (sretPtr + 0x1a0#64) .full wf0 ∗ ptsToU64 (sretPtr + 0x1a8#64) .full rb.x24 ∗
      ptsToU64 (sretPtr + 0x1b0#64) .full w918 ∗ ptsToU64 (sretPtr + 0x1b8#64) .full rb.x10 ∗
      ptsToU64 (sretPtr + 0x1c0#64) .full wc0 ∗ ptsToU64 (sretPtr + 0x1c8#64) .full rb.x26 ∗
      ptsToU64 (sretPtr + 0x1d0#64) .full rb.x22 ∗ ptsToU64 (sretPtr + 0x1d8#64) .full rb.x2 ∗
      ptsToU64 (sretPtr + 0x1e0#64) .full rb.x27 ∗ ptsToU64 (sretPtr + 0x1e8#64) .full rb.x14) =
      ptsTo (sretPtr + 0x190#64) .full p190 := by
    dsimp only [p190]; simp only [List.append_assoc]; iterate 11 rw [ptsTo_append (by simp), leBytes64_length]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
  have hm_mid : (ptsTo (sretPtr + 0x78#64) .full p78 ∗ ptsTo (sretPtr + 0x190#64) .full p190) =
      ptsTo ((sretPtr + 0x70#64) + 8#64) .full mid376 := by
    have m := merge_off (base := sretPtr) (o1 := 0x78) (o2 := 0x190) (n1 := 280) (n2 := 96)
      p78 p190 (by simp [p78, hr15, h90_len]) (by simp [p190])
    change (ptsTo (sretPtr + BitVec.ofNat 64 0x78) .full p78 ∗ ptsTo (sretPtr + BitVec.ofNat 64 0x190) .full p190) = _
    rw [m, hmid_eq, show sretPtr + BitVec.ofNat 64 0x78 = (sretPtr + 0x70#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
  have hb8_30 : (sretPtr + 8#64).toNat + 0x30 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hb8_68 : (sretPtr + 8#64).toNat + 0x68 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have h_au := pack_auth_hdrs m (sretPtr + 8#64) uc.auth up.capOrk up.bufOrk up.capOmk up.bufOmk
    hb8_30 up.ork_le up.ork63 up.ork_ne up.ork_bnd up.omk_le up.omk63 up.omk_ne up.omk_bnd
  have h_dk := pack_byteVec_hdr m ((sretPtr + 8#64) + 0x30#64) uc.dk up.capDk up.bufDk
    (add_ofNat_bound hb8_68 (by decide)) up.dk_le up.dk63 up.dk_ne up.dk_bnd
  have h_ct := pack_byteVec_hdr m ((sretPtr + 8#64) + 0x48#64) uc.ct1 up.capCt1 up.bufCt1
    (add_ofNat_bound hb8_68 (by decide)) up.ct_le up.ct63 up.ct_ne up.ct_bnd
  have h_dec := pack_polyDecoder_u64Done m.Block (sretPtr + 0x70#64) dec cap0 mid376
    (BitVec.ofNat 64 cap0) wd8 rb.x17 (add_ofNat_bound hsret (by decide)) hmid rfl hptsN hdone
  have h_tail := pack_tail_200 sretPtr rb.simd.v4 wa8 b94 s100 s250 s770 hs100 (by omega) hs770
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h_au h_dk h_ct h_dec ⊢
  sep_rw [Entails.of_eq hm78_190]; sep_rw [Entails.of_eq hm190_1f0]; sep_rw [Entails.of_eq hm_mid]
  sep_rw [h_au]; sep_rw [h_dk]; sep_rw [h_ct]; sep_rw [h_dec]; sep_rw [h_tail]
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro tail; rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro htail
  dsimp only [StatesResultOwn, StatesOwn, ChunkedEkSentCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine Entails.trans ?_ (sepExists_intro _ tail); refine pure_sepConj_intro_left ⟨hsret, htail⟩ ?_
  have hb8 : (sretPtr + 8#64).toNat + 0x1f8 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  refine Entails.trans (show _ ⊢ ptsToU64 sretPtr .full 6#64 ∗
    ((AuthenticatorOwn m.Block (sretPtr + 8#64) .full uc.auth ∗ SpqrByteVecOwn m.Block (sretPtr + 56#64) .full uc.dk ∗
        SpqrByteVecOwn m.Block (sretPtr + 80#64) .full uc.ct1 ∗ ptsToU64 (sretPtr + 104#64) .full uc.epoch) ∗
      PolyDecoderOwn m.Block (sretPtr + 112#64) .full dec) ∗ ptsTo (sretPtr + 512#64) .full tail by sep_perm) ?_
  exact sepConj_mono_right _ (sepConj_mono_left _
    (pure_sepConj_intro_left hb8 (sepConj_mono_left _ (pure_sepConj_intro_left hb8_68 Entails.rfl))))

/-! ## 2. `0x0968..0x0a98` Post-`PolyDecoder::from_pb` Staging (`arm4OkAtom`) -/

private theorem merge_s250_ok (sp0 : BitVec 64) (u250 mid376 : List (BitVec 8))
    (hu250 : u250.length = 0x20) (hmid : mid376.length = 376) :
    let l16 o := leBytes128 (word128OfBytesLE (readSlice mid376 o 16) 0)
    (ptsTo (sp0 + 0x250#64) .full u250 ∗ ptsTo (sp0 + 0x270#64) .full (l16 0x30 ++ l16 0x40) ∗
      ptsTo (sp0 + 0x290#64) .full (l16 0x50) ∗ ptsTo (sp0 + 0x2a0#64) .full (l16 0x60 ++ l16 0x70) ∗
      ptsTo (sp0 + 0x2c0#64) .full (l16 0x80 ++ l16 0x90) ∗ ptsTo (sp0 + 0x2e0#64) .full (l16 0xa0 ++ l16 0xb0) ∗
      ptsTo (sp0 + 0x300#64) .full (l16 0xc0 ++ l16 0xd0) ∗ ptsTo (sp0 + 0x320#64) .full (l16 0xe0 ++ l16 0xf0) ∗
      ptsTo (sp0 + 0x340#64) .full (l16 0x100) ∗ ptsToU64 (sp0 + 0x350#64) .full (word64OfBytesLE (readSlice mid376 0x110 8) 0)) =
      ptsTo (sp0 + 0x250#64) .full (u250 ++ readSlice mid376 0x30 0xe8) := by
  dsimp only; unfold ptsToU64
  have r16 : ∀ o, o + 16 ≤ 376 → leBytes128 (word128OfBytesLE (readSlice mid376 o 16) 0) = readSlice mid376 o 16 :=
    fun o _ => leBytes128_word128_readSlice16 mid376 o (by omega)
  rw [r16 0x30 (by decide), r16 0x40 (by decide), r16 0x50 (by decide), r16 0x60 (by decide), r16 0x70 (by decide),
    r16 0x80 (by decide), r16 0x90 (by decide), r16 0xa0 (by decide), r16 0xb0 (by decide), r16 0xc0 (by decide),
    r16 0xd0 (by decide), r16 0xe0 (by decide), r16 0xf0 (by decide), r16 0x100 (by decide),
    leBytes64_word64_readSlice8 mid376 0x110 (by omega),
    readSlice_adj_append mid376 0x30 16 16 (by omega), readSlice_adj_append mid376 0x60 16 16 (by omega),
    readSlice_adj_append mid376 0x80 16 16 (by omega), readSlice_adj_append mid376 0xa0 16 16 (by omega),
    readSlice_adj_append mid376 0xc0 16 16 (by omega), readSlice_adj_append mid376 0xe0 16 16 (by omega)]
  have step : ∀ (o s k n o2 kn : Nat), o + k = o2 → k + n = kn → s + kn ≤ 376 →
      (ptsTo (sp0 + BitVec.ofNat 64 o) .full (readSlice mid376 s k) ∗
        ptsTo (sp0 + BitVec.ofNat 64 o2) .full (readSlice mid376 (s + k) n)) =
      ptsTo (sp0 + BitVec.ofNat 64 o) .full (readSlice mid376 s kn) := fun o s k n o2 kn ho hkn h => by
    subst hkn; rw [merge_off (base := sp0) (o1 := o) (o2 := o2) (n1 := k) (n2 := n) (ho := ho) (h64 := by omega)
      (readSlice mid376 s k) (readSlice mid376 (s + k) n) (readSlice_length (by omega)) (readSlice_length (by omega)),
      readSlice_adj_append mid376 s k n (by omega)]
  rw [step 0x340 0x100 16 8 0x350 24 rfl rfl (by decide), step 0x320 0xe0 32 24 0x340 56 rfl rfl (by decide),
    step 0x300 0xc0 32 56 0x320 88 rfl rfl (by decide), step 0x2e0 0xa0 32 88 0x300 120 rfl rfl (by decide),
    step 0x2c0 0x80 32 120 0x2e0 152 rfl rfl (by decide), step 0x2a0 0x60 32 152 0x2c0 184 rfl rfl (by decide),
    step 0x290 0x50 16 184 0x2a0 200 rfl rfl (by decide), step 0x270 0x30 32 200 0x290 232 rfl rfl (by decide)]
  exact merge_off (base := sp0) (o1 := 0x250) (o2 := 0x270) (n1 := 32) (n2 := 232)
    u250 (readSlice mid376 0x30 232) hu250 (readSlice_length (by omega))

omit [SepPersistent ctx] in
private theorem merge_s360_ok (sp0 : BitVec 64) (mid376 u370 u388 : List (BitVec 8))
    (hmid : mid376.length = 376) (hu370 : u370.length = 16) (hu388 : u388.length = 8) :
    (ptsTo (sp0 + 0x360#64) .full (writeSlice (leBytes128 (word128OfBytesLE (readSlice mid376 0x19 16) 0)) 15
          (readSlice (leBytes64 (word64OfBytesLE (readSlice mid376 0x28 8) 0)) 0 1) ++
        writeSlice u370 0 (readSlice (leBytes64 (word64OfBytesLE (readSlice mid376 0x28 8) 0)) 1 7)) ∗
      ptsTo (sp0 + 0x380#64) .full (writeSlice (leBytes64 (word64OfBytesLE (readSlice mid376 1 8) 0)) 7
          (readSlice (leBytes64 (word64OfBytesLE (readSlice mid376 8 8) 0)) 0 1) ++
        writeSlice u388 0 (readSlice (leBytes64 (word64OfBytesLE (readSlice mid376 8 8) 0)) 1 7))) =
      ptsTo (sp0 + 0x360#64) .full (((readSlice mid376 0x19 16).take 15 ++ readSlice mid376 0x28 8 ++ u370.drop 7) ++
        ((readSlice mid376 1 8).take 7 ++ readSlice mid376 8 8 ++ u388.drop 7)) := by
  rw [leBytes128_word128_readSlice16 mid376 0x19 (by omega), leBytes64_word64_readSlice8 mid376 0x28 (by omega),
    leBytes64_word64_readSlice8 mid376 1 (by omega), leBytes64_word64_readSlice8 mid376 8 (by omega)]
  have hr16 : (readSlice mid376 0x19 16).length = 16 := readSlice_length (by omega)
  have hr28 : (readSlice mid376 0x28 8).length = 8 := readSlice_length (by omega)
  have hr01 : (readSlice mid376 1 8).length = 8 := readSlice_length (by omega)
  have hr08 : (readSlice mid376 8 8).length = 8 := readSlice_length (by omega)
  rw [ws_overlap_8 15 _ _ _ hr16 (by omega) hr28, ws_overlap_8 7 _ _ _ hr01 (by omega) hr08]
  exact merge_off (base := sp0) (o1 := 0x360) (o2 := 0x380) (n1 := 32) (n2 := 16)
    ((readSlice mid376 0x19 16).take 15 ++ readSlice mid376 0x28 8 ++ u370.drop 7)
    ((readSlice mid376 1 8).take 7 ++ readSlice mid376 8 8 ++ u388.drop 7)
    (by simp [List.length_take, List.length_drop, hr16, hr28, hu370])
    (by simp [List.length_take, List.length_drop, hr01, hr08, hu388])

omit [SepPersistent ctx] in
private theorem split_s770_ok (sp0 : BitVec 64) (wCap0 wPtsN wDone : BitVec 64) (mid376 : List (BitVec 8))
    (hmid : mid376.length = 376) :
    (ptsToU64 (sp0 + 0x770#64) .full wCap0 ∗ ptsTo (sp0 + 0x778#64) .full mid376 ∗
      ptsToU64 (sp0 + 0x8f0#64) .full wPtsN ∗ ptsToU64 (sp0 + 0x8f8#64) .full wDone ∗ ptsToUninit (sp0 + 0x900#64) 0x10) ⊢
      |==> (ptsTo (sp0 + 0x770#64) .full (leBytes64 wCap0 ++ mid376.take 32) ∗ ptsToUninit (sp0 + 0x798#64) 0x178) := by
  have hm_split : ptsTo (sp0 + 0x778#64) .full mid376 =
      (ptsTo (sp0 + 0x778#64) .full (mid376.take 32) ∗ ptsTo (sp0 + 0x798#64) .full (mid376.drop 32)) := by
    conv_lhs => rw [← List.take_append_drop 32 mid376]
    rw [ptsTo_append (by simp [List.length_take, List.length_drop, hmid]),
      show (mid376.take 32).length = 32 by simp [List.length_take, hmid],
      show (sp0 + 0x778#64) + BitVec.ofNat 64 32 = sp0 + 0x798#64 by rw [BitVec.add_assoc]; rfl]
  have hm_s770 := merge_off (base := sp0) (o1 := 0x770) (o2 := 0x778) (n1 := 8) (n2 := 32)
    (leBytes64 wCap0) (mid376.take 32) (leBytes64_length _) (by simp [List.length_take, hmid])
  have hd344 : ptsTo (sp0 + 0x798#64) .full (mid376.drop 32) ⊢ |==> ptsToUninit (sp0 + 0x798#64) 344 := by
    have hl : (mid376.drop 32).length = 344 := by simp [List.length_drop, hmid]
    rw [← hl]; exact ptsTo_uninit_of_full _ _
  unfold ptsToU64 at *; sep_rw [Entails.of_eq hm_split]; sep_rw [Entails.of_eq hm_s770]
  exact bupd_seq (bupd_intro _) (bupd_join_off sp0 0x798 344 32 0x8f0 0x178 hd344
    (bupd_join_off sp0 0x8f0 8 24 0x8f8 32 (f8 sp0 0x8f0 wPtsN)
      (bupd_join_off sp0 0x8f8 8 16 0x900 24 (f8 sp0 0x8f8 wDone) (u0 sp0 0x900 0x10))))

omit [SepPersistent ctx] in
private theorem reclaim_arm4_gaps (sp0 : BitVec 64) (v30 : BitVec 128)
    (w48 w50a w50b w68 w80a w80b w98 wb0 we0 wf8 : BitVec 64) :
    (ptsToUninit sp0 0x30 ∗ ptsTo (sp0 + 0x30#64) .full (leBytes128 v30) ∗ ptsToUninit (sp0 + 0x40#64) 8 ∗
      ptsToU64 (sp0 + 0x48#64) .full w48 ∗ ptsTo (sp0 + 0x50#64) .full (leBytes64 w50a ++ leBytes64 w50b) ∗
      ptsToUninit (sp0 + 0x60#64) 8 ∗ ptsToU64 (sp0 + 0x68#64) .full w68 ∗ ptsToUninit (sp0 + 0x70#64) 0x10 ∗
      ptsTo (sp0 + 0x80#64) .full (leBytes64 w80a ++ leBytes64 w80b) ∗ ptsToUninit (sp0 + 0x90#64) 4 ∗
      ptsToU64 (sp0 + 0x98#64) .full w98 ∗ ptsToUninit (sp0 + 0xa0#64) 8 ∗ ptsToU64 (sp0 + 0xb0#64) .full wb0 ∗
      ptsToUninit (sp0 + 0xb8#64) 4 ∗ ptsToUninit (sp0 + 0xc8#64) 0x10 ∗ ptsToU64 (sp0 + 0xe0#64) .full we0 ∗
      ptsToUninit (sp0 + 0xe8#64) 8 ∗ ptsToU64 (sp0 + 0xf8#64) .full wf8 ∗ ptsToUninit (sp0 + 0x248#64) 8 ∗
      ptsToUninit (sp0 + 0x358#64) 8 ∗ ptsToUninit (sp0 + 0x390#64) 0x3e0 ∗ ptsToUninit (sp0 + 0x798#64) 0x178) ⊢
      |==> OkStageGaps sp0 := by
  dsimp only [OkStageGaps]; have u := bupd_intro
  rw [ptsTo_leBytes64_pair (sp0 + 0x50#64), ptsTo_leBytes64_pair (sp0 + 0x80#64)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hb30 : ptsTo (sp0 + 0x30#64) .full (leBytes128 v30) ⊢ |==> ptsToUninit (sp0 + 0x30#64) 16 := by
    simpa [leBytes128] using ptsTo_uninit_of_full (sp0 + 0x30#64) (leBytes128 v30)
  have h94_b := bupd_join_off sp0 0x50 8 0x3c 0x58 0x44 (f8 sp0 0x50 w50a) (bupd_join_off sp0 0x58 8 0x34 0x60 0x3c (f8 sp0 0x58 w50b)
    (bupd_join_off sp0 0x60 8 0x2c 0x68 0x34 (u0 sp0 0x60 8) (bupd_join_off sp0 0x68 8 0x24 0x70 0x2c (f8 sp0 0x68 w68)
      (bupd_join_off sp0 0x70 0x10 0x14 0x80 0x24 (u0 sp0 0x70 0x10) (bupd_join_off sp0 0x80 8 0x0c 0x88 0x14 (f8 sp0 0x80 w80a)
        (bupd_join_off sp0 0x88 8 4 0x90 0x0c (f8 sp0 0x88 w80b) (u0 sp0 0x90 4)))))))
  have h94 := bupd_join_zero sp0 0x30 0x64 0x94 (bupd_intro (ptsToUninit sp0 0x30))
    (bupd_join_off sp0 0x30 16 0x54 0x40 0x64 hb30 (bupd_join_off sp0 0x40 8 0x4c 0x48 0x54 (u0 sp0 0x40 8)
      (bupd_join_off sp0 0x48 8 0x44 0x50 0x4c (f8 sp0 0x48 w48) h94_b)))
  exact Entails.trans (by sep_perm)
    (bupd_seq h94 (bupd_seq (bupd_join_off sp0 0x98 8 8 0xa0 0x10 (f8 sp0 0x98 w98) (u0 sp0 0xa0 8))
      (bupd_seq (bupd_join_off sp0 0xb0 8 4 0xb8 0x0c (f8 sp0 0xb0 wb0) (u0 sp0 0xb8 4))
        (bupd_seq (u _) (bupd_seq (bupd_join_off sp0 0xe0 8 8 0xe8 0x10 (f8 sp0 0xe0 we0) (u0 sp0 0xe8 8))
          (bupd_seq (f8 sp0 0xf8 wf8) (bupd_seq (u _) (bupd_seq (u _) (bupd_seq (u _) (u _))))))))))

private theorem arm4_mid376_eq (mid376 u250 u370 u388 : List (BitVec 8))
    (hmid : mid376.length = 376) (hu250 : u250.length = 0x20) (hu370 : u370.length = 16) (_hu388 : u388.length = 8) :
    let s360 := ((readSlice mid376 0x19 16).take 15 ++ readSlice mid376 0x28 8 ++ u370.drop 7) ++
      ((readSlice mid376 1 8).take 7 ++ readSlice mid376 8 8 ++ u388.drop 7)
    let r8 o := leBytes64 (word64OfBytesLE (readSlice mid376 o 8) 0)
    ((([(BitVec.zeroExtend 64 ((readSlice mid376 0 1).getD 0 0#8)).truncate 8] ++ readSlice s360 0x20 15) ++
      r8 0x10 ++ sretBytes090_190 (leBytes32 (BitVec.zeroExtend 32 ((readSlice mid376 0x18 1).getD 0 0#8)))
        (u250 ++ readSlice mid376 0x30 0xe8) s360) ++
      (r8 0x118 ++ r8 0x120 ++ r8 0x128 ++ r8 0x130 ++ r8 0x138 ++ r8 0x140 ++
        r8 0x148 ++ r8 0x150 ++ r8 0x158 ++ r8 0x160 ++ r8 0x168 ++ r8 0x170)) = mid376 := by
  intro s360 r8
  have hr16 : (readSlice mid376 0x19 16).length = 16 := readSlice_length (by omega)
  have hr28 : (readSlice mid376 0x28 8).length = 8 := readSlice_length (by omega)
  have hr01 : (readSlice mid376 1 8).length = 8 := readSlice_length (by omega)
  have hr08 : (readSlice mid376 8 8).length = 8 := readSlice_length (by omega)
  have rw8 : ∀ o, o + 8 ≤ 376 → r8 o = readSlice mid376 o 8 := fun o _ => leBytes64_word64_readSlice8 mid376 o (by omega)
  have hs360_lo : s360.take 23 = readSlice mid376 0x19 23 := by
    dsimp only [s360]
    have h23 : ((readSlice mid376 0x19 16).take 15 ++ readSlice mid376 0x28 8).length = 23 := by simp [List.length_take, hr16, hr28]
    rw [List.append_assoc ((readSlice mid376 0x19 16).take 15 ++ _), List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have ht15 : (readSlice mid376 0x19 16).take 15 = readSlice mid376 0x19 15 := by unfold readSlice; simp [List.take_take]
    rw [ht15, readSlice_adj_append mid376 0x19 15 8 (by omega)]
  have hs360_hi : readSlice s360 0x20 15 = readSlice mid376 1 15 := by
    change (s360.drop 32).take 15 = readSlice mid376 1 15; dsimp only [s360]
    have h32 : ((readSlice mid376 0x19 16).take 15 ++ readSlice mid376 0x28 8 ++ u370.drop 7).length = 32 := by
      simp [List.length_take, List.length_drop, hu370, hr16, hr28]
    have h15 : ((readSlice mid376 1 8).take 7 ++ readSlice mid376 8 8).length = 15 := by simp [List.length_take, hr01, hr08]
    rw [← h32, List.drop_left, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have ht7 : (readSlice mid376 1 8).take 7 = readSlice mid376 1 7 := by unfold readSlice; simp [List.take_take]
    rw [ht7, readSlice_adj_append mid376 1 7 8 (by omega)]
  have hs250_dr : (u250 ++ readSlice mid376 0x30 0xe8).drop 0x20 = readSlice mid376 0x30 0xe8 := by rw [← hu250, List.drop_left]
  have hb0 : [(BitVec.zeroExtend 64 ((readSlice mid376 0 1).getD 0 0#8)).truncate 8] = readSlice mid376 0 1 := by
    have ht : (BitVec.zeroExtend 64 ((readSlice mid376 0 1).getD 0 0#8)).truncate 8 =
        (readSlice mid376 0 1).getD 0 0#8 := by ext i hi; simp
    rw [ht, singleton_getD_readSlice1 mid376 0 (by omega)]
  have hbbc0 : [(leBytes32 (BitVec.zeroExtend 32 ((readSlice mid376 0x18 1).getD 0 0#8))).getD 0 0#8] =
      readSlice mid376 0x18 1 := by
    have ht : (leBytes32 (BitVec.zeroExtend 32 ((readSlice mid376 0x18 1).getD 0 0#8))).getD 0 0#8 =
        (readSlice mid376 0x18 1).getD 0 0#8 := by dsimp only [leBytes32, List.getD, Option.getD]; ext i hi; simp [hi]; omega
    rw [ht, singleton_getD_readSlice1 mid376 0x18 (by omega)]
  dsimp only [sretBytes090_190]
  rw [hs360_hi, hs360_lo, hs250_dr, hb0, hbbc0, rw8 0x10 (by decide), rw8 0x118 (by decide), rw8 0x120 (by decide),
    rw8 0x128 (by decide), rw8 0x130 (by decide), rw8 0x138 (by decide), rw8 0x140 (by decide), rw8 0x148 (by decide),
    rw8 0x150 (by decide), rw8 0x158 (by decide), rw8 0x160 (by decide), rw8 0x168 (by decide), rw8 0x170 (by decide)]
  simp only [List.append_assoc]; iterate 17 rw [readSlice_adj_append mid376 _ _ _ (by omega)]
  unfold readSlice; rw [List.drop_zero, List.take_of_length_le (by omega)]

private theorem hx28_eq_lem (wCt : BitVec 64) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 16 (wCt >>> 40)) |||
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (BitVec.truncate 8 (wCt >>> 56)) <<< 16)) =
    (BitVec.zeroExtend 64 ((wCt >>> 40).truncate 16)).truncate 32 ||| ((BitVec.zeroExtend 64 ((wCt >>> 56).truncate 8)).truncate 32 <<< 16) := by
  ext i hi; simp
private theorem v3_lo_eq (v30 : BitVec 128) (w : BitVec 64) :
    ((v30 &&& 18446744073709551615#128) ||| ((BitVec.zeroExtend 128 w &&& 18446744073709551615#128) <<< 64)).truncate 64 = v30.truncate 64 := by
  ext i hi; simp
private theorem v3_hi_eq (v30 : BitVec 128) (w : BitVec 64) :
    (((v30 &&& 18446744073709551615#128) ||| ((BitVec.zeroExtend 128 w &&& 18446744073709551615#128) <<< 64)) >>> 64).truncate 64 = w := by
  have hm : ∀ k, (18446744073709551615#128).getLsbD k = decide (k < 64) := fun k => Nat.testBit_two_pow_sub_one 64 k
  ext i hi; simp; rw [hm (64 + i), hm i]
  simp [decide_eq_true (show 64 + i < 128 by omega), decide_eq_true (show i < 128 by omega), hi]

set_option maxRecDepth 65536 in
private theorem exec_arm4_ok_0968 (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb : MachineRegs)
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (uc : EkSentCt1Received (spqrAuthApi F)) (up : UcParts m uc)
    (v30 : BitVec 128) (dec : PolyDecoder) (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat) (hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hv30 : v30.truncate 64 = uc.epoch)
    (hfst : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok (.ekSentCt1Received { uc := uc, receiving_ct2 := dec }))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = BitVec.zeroExtend 64 (((BitVec.ofNat 64 uc.ct1.length) >>> 8).truncate 32))
    (hx21 : rb.x21 = BitVec.zeroExtend 64 (((BitVec.ofNat 64 uc.ct1.length) >>> 56).truncate 8))
    (hx22 : rb.x22 = BitVec.zeroExtend 64 (((BitVec.ofNat 64 uc.ct1.length) >>> 40).truncate 16))
    (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x770#64) (hx24 : rb.x24 = BitVec.ofNat 64 up.capOmk) (hx26 : rb.x26 = up.bufOrk)
    (hx27 : rb.x27 = (rb0.sp - 0x980#64) + 0x710#64) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0968#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 subSN ∗ ptsToUninit sretPtr 0x3a0 ∗ Arm4SpillOwn m sp0 uc up v30 ∗
        PolyDecoderOwn m.Block (sp0 + 0x770#64) .full dec ∗ ptsToUninit (sp0 + 0x900#64) 0x10 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗ up.liveHeaps ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  refine reaches_rw_in (unpack_polyDecoderOwn m.Block (sp0 + 0x770#64) dec) (by sep_frame; exact Entails.rfl) ?_
  conv in (_ ∗ _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun cap0 => Reaches.exists_left fun mid376 => Reaches.exists_left fun pad7 =>
    Reaches.exists_left fun ⟨_, hcap0_63, hmid, hpad7⟩ => ?_
  set bDone : BitVec 8 := if dec.isComplete then 1#8 else 0#8; set wDone : BitVec 64 := word64OfBytesLE (bDone :: pad7) 0
  have hm_done : (ptsToU8 ((sp0 + 0x770#64) + 0x188#64) .full bDone ∗ ptsTo ((sp0 + 0x770#64) + 0x189#64) .full pad7) =
      ptsToU64 (sp0 + 0x8f8#64) .full wDone := by
    have hle : leBytes64 wDone = bDone :: pad7 := by
      rw [Carbon.Pure.leBytes64_word64OfBytesLE (by simp [hpad7]), List.drop_zero, List.take_of_length_le (by simp [hpad7])]
    unfold ptsToU64 ptsToU8; rw [hle]; change _ = ptsTo (sp0 + 0x8f8#64) .full ([bDone] ++ pad7)
    rw [ptsTo_append (by simp [hpad7])]; simp only [List.length_singleton, BitVec.add_assoc]; rfl
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm_done ⊢
  refine reaches_rw_in (Entails.of_eq hm_done) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [Arm4SpillOwn]; rw [split_uninit_off sp0 0x90 4 4 8, split_uninit_off sp0 0xa0 8 8 0x10,
    split_uninit_off sp0 0xb8 4 0x24 0x28, split_uninit_off sp0 0xbc 4 0x20 0x24, split_uninit_off sp0 0xc0 8 0x18 0x20,
    split_uninit_off sp0 0xc8 0x10 8 0x18, split_uninit_off sp0 0xe8 8 8 0x10, split_uninit_off sp0 0x100 0x148 0x148 0x290,
    split_uninit_off sp0 0x248 8 0x140 0x148, split_uninit_off sp0 0x250 0x20 0x120 0x140, split_uninit_off sp0 0x270 0x20 0x100 0x120,
    split_uninit_off sp0 0x290 0x10 0xf0 0x100, split_uninit_off sp0 0x2a0 0x20 0xd0 0xf0, split_uninit_off sp0 0x2c0 0x20 0xb0 0xd0,
    split_uninit_off sp0 0x2e0 0x20 0x90 0xb0, split_uninit_off sp0 0x300 0x20 0x70 0x90, split_uninit_off sp0 0x320 0x20 0x50 0x70,
    split_uninit_off sp0 0x340 0x10 0x40 0x50, split_uninit_off sp0 0x350 8 0x38 0x40, split_uninit_off sp0 0x358 8 0x30 0x38,
    split_uninit_off sp0 0x360 0x10 0x20 0x30, split_uninit_off sp0 0x370 0x10 0x10 0x20, split_uninit_off sp0 0x380 8 8 0x10]
  refine mat_bytes_in (sp0 + 0x94#64) 4 (by sep_frame; exact Entails.rfl) fun b94 hb94 =>
    mat_u64_in (sp0 + 0xa8#64) (by sep_frame; exact Entails.rfl) fun wa8 =>
    mat_bytes_in (sp0 + 0x100#64) 0x148 (by sep_frame; exact Entails.rfl) fun s100 hs100 =>
    mat_bytes_in (sp0 + 0x250#64) 0x20 (by sep_frame; exact Entails.rfl) fun u250 hu250 =>
    mat_bytes_in (sp0 + 0x370#64) 0x10 (by sep_frame; exact Entails.rfl) fun u370 hu370 =>
    mat_bytes_in (sp0 + 0x388#64) 8 (by sep_frame; exact Entails.rfl) fun u388 hu388 => ?_
  have hven7e8 := hpl.ven_states_from_pb 0x27e8 (by decide)
  have hgo26d0 := fun (rbOk : MachineRegs) (bbc : List (BitVec 8)) (wc0 wd8 wf0 : BitVec 64)
      (s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64) (hbbc : bbc.length = 4) (hs250 : s250.length = 0x108)
      (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28) (hcsOk : CsStatesFrame rb0 rbOk)
      (hspOk : rbOk.sp = rb0.sp - 0x980#64) (hx19Ok : rbOk.x19 = sretPtr) (hx23Ok : rbOk.x23 = (rb0.sp - 0x980#64) + 0x360#64)
      (hx25Ok : rbOk.x25 = (rb0.sp - 0x980#64) + 0x250#64) (hx29Ok : rbOk.x29 = (rb0.sp - 0x980#64) + 0x920#64)
      (hpack : (SretWritten sretPtr rbOk b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
        (up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376)) ⊢
        StatesResultOwn (F := F) m.Block sretPtr .full (States.from_pb spqrPolyApi (spqrAuthApi F) pb)) =>
    exec_ok_26d0 deps rb0 rbOk pbPtr sretPtr pb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918
      (up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376) physAvail slotsAvail physNeed slotsNeed subSN pa sa
      hcode hven7e8 hsp0 hsp980 hsret_al hsret hb94 hbbc hs100 hs250 hs360 hs770 hcsOk hspOk hx19Ok hx23Ok hx25Ok hx29Ok hpa hsa hpack
  have hok_code : ctx ⊢ CodeAtomLoaded arm4OkAtom (shiftStatesAt pl 0x968#64) := Entails.trans hcode codeAtomLoaded_arm4Ok
  clear hcode; set wCt := BitVec.ofNat 64 uc.ct1.length
  have hrb : rb =
      { rb with sp := sp0, x19 := sretPtr, x20 := BitVec.zeroExtend 64 ((wCt >>> 8).truncate 32),
                x21 := BitVec.zeroExtend 64 ((wCt >>> 56).truncate 8), x22 := BitVec.zeroExtend 64 ((wCt >>> 40).truncate 16),
                x23 := sp0 + 0x770#64, x24 := BitVec.ofNat 64 up.capOmk, x26 := up.bufOrk, x27 := sp0 + 0x710#64, x29 := sp0 + 0x920#64 } := by
    dsimp only [sp0, wCt] at *; cases rb; subst hsp hx19 hx20 hx21 hx22 hx23 hx24 hx26 hx27 hx29; rfl
  conv in regsOwn _ => rw [hrb]
  rw [← shiftStatesAt_addr pl (id := arm4OkAtom.id) 0x968#64 0#64 0x968#64]; sym_steps to 0x08; sym_branch hbr_err
  · exfalso; exact ofNat64_ne_nicheMinus1 hcap0_63 ((cmn_minus1_beq_iff _).mp hbr_err)
  · sym_steps to 0x1d68; rw [shiftStatesAt_addr pl (id := arm4OkAtom.id) 0x968#64 0x1d68#64 0x26d0#64]
    set s360 := ((readSlice mid376 0x19 16).take 15 ++ readSlice mid376 0x28 8 ++ u370.drop 7) ++
      ((readSlice mid376 1 8).take 7 ++ readSlice mid376 8 8 ++ u388.drop 7)
    have hs360 : s360.length = 0x30 := by
      have hr16 : (readSlice mid376 0x19 16).length = 16 := readSlice_length (by omega)
      have hr28 : (readSlice mid376 0x28 8).length = 8 := readSlice_length (by omega)
      have hr01 : (readSlice mid376 1 8).length = 8 := readSlice_length (by omega)
      have hr08 : (readSlice mid376 8 8).length = 8 := readSlice_length (by omega)
      simp [s360, List.length_take, List.length_drop, hr16, hr28, hr01, hr08, hu370, hu388]
    set s770 := leBytes64 (BitVec.ofNat 64 cap0) ++ mid376.take 32
    refine reaches_rw_in (Entails.of_eq (merge_s250_ok sp0 u250 mid376 hu250 hmid)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_rw_in (Entails.of_eq (merge_s360_ok sp0 mid376 u370 u388 hmid hu370 hu388)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (split_s770_ok sp0 (BitVec.ofNat 64 cap0) (BitVec.ofNat 64 dec.ptsNeeded) wDone mid376 hmid)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (reclaim_arm4_gaps sp0 v30 (BitVec.ofNat 64 uc.auth.macKey.length)
      (BitVec.zeroExtend 64 (wCt.truncate 8)) up.bufCt1 (BitVec.ofNat 64 up.capOrk)
      (BitVec.ofNat 64 up.capCt1) (BitVec.ofNat 64 uc.dk.length) up.bufDk up.bufOmk
      (BitVec.ofNat 64 up.capDk) (BitVec.ofNat 64 uc.auth.rootKey.length)) (by sep_frame; exact Entails.rfl) ?_
    refine jump_join (hgo26d0 _ (leBytes32 (BitVec.zeroExtend 32 ((readSlice mid376 0x18 1).getD 0 0#8)))
      (word64OfBytesLE (readSlice mid376 328 8) 0) (BitVec.ofNat 64 dec.ptsNeeded)
      (word64OfBytesLE (readSlice mid376 296 8) 0) (u250 ++ readSlice mid376 0x30 0xe8) s360 s770
      (word64OfBytesLE (readSlice mid376 312 8) 0) rfl
      (by simp [hu250, readSlice_length (show 0x30 + 0xe8 ≤ mid376.length by omega)]) hs360
      (by simp [s770, List.length_take, hmid]) (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl ?_)
      (by dsimp only [OkStageOwn, sp0, s360, s770]; unfold ptsToU64; simp only [Nat.reduceAdd]; sep_perm)
    rw [hfst]
    refine pack_arm4_ok sretPtr _ b94 wa8 _ _ _ _ s100 _ s360 s770 _ uc up dec cap0 mid376
      hsret hs100 (by simp [hu250, readSlice_length (show 0x30 + 0xe8 ≤ mid376.length by omega)]) hs360
      (by simp [s770, List.length_take, hmid]) hmid rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by dsimp only; rw [hx28_eq_lem wCt]; exact reassemble_1_4_2_1 wCt)
      (by dsimp only; rw [v3_lo_eq, hv30]) (v3_hi_eq v30 (BitVec.ofNat 64 cap0))
      (arm4_mid376_eq mid376 u250 u370 u388 hmid hu250 hu370 hu388) rfl (truncate8_word64_cons bDone pad7 hpad7)

theorem exec_arm4_after_polyDec_0968 (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb : MachineRegs)
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (uc : EkSentCt1Received (spqrAuthApi F)) (up : UcParts m uc)
    (v30 : BitVec 128) (res : Except PolynomialError PolyDecoder) (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hsub : deps.deallocSN ≤ subSN) (hv30 : v30.truncate 64 = uc.epoch)
    (hfst : match res with
      | .error _ => States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode)
      | .ok dec => States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok (.ekSentCt1Received { uc := uc, receiving_ct2 := dec }))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = BitVec.zeroExtend 64 (((BitVec.ofNat 64 uc.ct1.length) >>> 8).truncate 32))
    (hx21 : rb.x21 = BitVec.zeroExtend 64 (((BitVec.ofNat 64 uc.ct1.length) >>> 56).truncate 8))
    (hx22 : rb.x22 = BitVec.zeroExtend 64 (((BitVec.ofNat 64 uc.ct1.length) >>> 40).truncate 16))
    (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x770#64) (hx24 : rb.x24 = BitVec.ofNat 64 up.capOmk) (hx26 : rb.x26 = up.bufOrk)
    (hx27 : rb.x27 = (rb0.sp - 0x980#64) + 0x710#64) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0968#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 subSN ∗ ptsToUninit sretPtr 0x3a0 ∗ Arm4SpillOwn m sp0 uc up v30 ∗
        PolyDecoderFromPbOutOwn m.Block (sp0 + 0x770#64) res ∗ ptsToUninit (sp0 + 0x900#64) 0x10 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗ up.liveHeaps ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hsp0_16 : sp0.toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp980)]; change (rb0.sp.toNat - 0x980) % 16 = 0; omega
  cases res with
  | error pe =>
    dsimp only [PolyDecoderFromPbOutOwn] at hfst ⊢
    conv in (_ ∗ _) => simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun _ => ?_
    have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x24 := BitVec.ofNat 64 up.capOmk, x26 := up.bufOrk } := by
      dsimp only [sp0] at *; cases rb; subst hsp hx19 hx24 hx26; rfl
    conv in regsOwn _ => rw [hrb]
    sym_steps to 0x0970; sym_branch _hbr
    have h770 : (ptsToU64 (sp0 + 0x770#64) .full vecNoneNicheWord ∗ ptsToU8 ((sp0 + 0x770#64) + 8#64) .full (polyErrTagByte pe) ∗
        ptsToUninit ((sp0 + 0x770#64) + 9#64) (0x190 - 9) ∗ ptsToUninit (sp0 + 0x900#64) 0x10) ⊢ |==> ptsToUninit (sp0 + 0x770#64) 0x1a0 := by
      have h1 : ptsToU8 ((sp0 + 0x770#64) + 8#64) .full (polyErrTagByte pe) ⊢ |==> ptsToUninit ((sp0 + 0x770#64) + 8#64) 1 :=
        ptsTo_uninit_of_full _ [polyErrTagByte pe]
      have h900 : (sp0 + 0x770#64) + BitVec.ofNat 64 0x190 = sp0 + 0x900#64 := by rw [BitVec.add_assoc]; rfl
      exact Entails.trans (show _ ⊢ (ptsToU64 (sp0 + 0x770#64) .full vecNoneNicheWord ∗
        (ptsToU8 ((sp0 + 0x770#64) + 8#64) .full (polyErrTagByte pe) ∗ ptsToUninit ((sp0 + 0x770#64) + 9#64) 391)) ∗
        ptsToUninit (sp0 + 0x900#64) 0x10 by sep_perm)
        (bupd_join_zero (sp0 + 0x770#64) 0x190 0x10 0x1a0 (bupd_join_zero (sp0 + 0x770#64) 8 392 0x190 (forget_u64 _ _)
          (by simpa [BitVec.add_assoc] using bupd_join_zero ((sp0 + 0x770#64) + 8#64) 1 391 392 h1 (bupd_intro _)))
          (by rw [h900]; exact bupd_intro _))
    refine reaches_bupd_in h770 (by sep_frame; exact Entails.rfl)
      (jump_join (exec_drop_uc_2000 deps rb0 _ pbPtr sretPtr uc up v30 pb physAvail slotsAvail
        physNeed slotsNeed subSN pa sa hpl hcode hsp0 hsp980 hsret hsub hfst ?_ rfl rfl rfl rfl hpa hsa) (by sep_perm))
    exact csStatesFrame_step hcsF _
  | ok dec =>
    exact exec_arm4_ok_0968 deps rb0 rb pbPtr sretPtr pb uc up v30 dec physAvail slotsAvail physNeed slotsNeed subSN pa sa
      hpl hcode hsp0 hsp980 hsp0_16 hsret_al hsret hv30 hfst hcsF hsp hx19 hx20 hx21 hx22 hx23 hx24 hx26 hx27 hx29 hpa hsa
end Arm4Stage
end LibsignalBinary.Proofs.Spqr.StatesFromPbArm4b
