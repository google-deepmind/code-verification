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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm2a
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm2b
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm2c
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm2h
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 2: `HeaderSent` (`StatesFromPbArm2`)

Proves jump-table Arm `2` (`0x01dc`, `Some(InnerState::HeaderSent(v))`, 399 arm-local insns) in
`LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs emp ptsTo ptsToU64 ptsToUninit regsOwn
  StackBelow Reaches bupd_trans sepConj_assoc sepConj_mono emp_sepConj sepExists_intro
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left ptsTo_append
  ptsTo_uninit_of_full ptsToUninit_add)
open Carbon.Pure (readSlice readSlice_length)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (V1State States spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (ChunkedHeaderSentPBOwn OptUnchunkedEkSentPBOwn
  UnchunkedEkSentPBOwn OptProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbPlacement
  SpqrStatesFromPbDeps leBytes64_length add_ofNat_bound ofNat64_ne_nicheMinus1)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reaches_bupd_in reaches_rw_in
  reaches_merge_uninit_in open_byteVec_in forget_u64 forget_optNiche_none reclaim_ite_buf
  cmn_minus1_beq_iff jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed CsStatesFrame StatesCalleeSavedSlots StatesPostGoal csStatesFrame_step)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (leBytes128_word128_readSlice16
  readSlice_adj_append)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryRegs ArmEntryBounds)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt shiftStatesAt_addr)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm2a (sub01dcAtom codeAtomLoaded_sub01dc
  sub0cf0Atom codeAtomLoaded_sub0cf0 merge_pts_off OptEncHeap unpack_optPolyEncPB
  OptDecHeap unpack_optPolyDecPB optDec_some_pure OptUcEkHeap unpack_optUcEkPB repack_optUcEkPB
  Arm2Env Arm2AuthEnv VecProps IteBuf Arm2Goal)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm2b (arm2_err_1144)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm2c (arm2_err_023c arm2_err_1228 arm2_err_11f8)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm2h (arm2_clone_rk_0d4c)

/-! ## 1. `0x0cf0..0x0d4c` (`Unchunked.EkSent` Validation & Unpack) -/

private theorem split_stack_0cf0 (sp0 : BitVec 64) :
    ptsToUninit sp0 0x390 =
    (ptsToUninit sp0 0x60 ∗ ptsToUninit (sp0 + 0x60#64) 8 ∗ ptsToUninit (sp0 + 0x68#64) 0x38 ∗
      ptsToUninit (sp0 + 0xa0#64) 8 ∗ ptsToUninit (sp0 + 0xa8#64) 0x20 ∗
      ptsToUninit (sp0 + 0xc8#64) 8 ∗ ptsToUninit (sp0 + 0xd0#64) 8 ∗
      ptsToUninit (sp0 + 0xd8#64) 8 ∗ ptsToUninit (sp0 + 0xe0#64) 8 ∗
      ptsToUninit (sp0 + 0xe8#64) 8 ∗ ptsToUninit (sp0 + 0xf0#64) 8 ∗
      ptsToUninit (sp0 + 0xf8#64) 8 ∗ ptsToUninit (sp0 + 0x100#64) 0x290) := by
  rw [ptsToUninit_add (addr := sp0) (m := 0x60) (n := 0x330) (by decide),
    ptsToUninit_add (addr := sp0 + 0x60#64) (m := 8) (n := 0x328) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x68#64) (m := 0x38) (n := 0x2f0) (by decide),
    ptsToUninit_add (addr := (sp0 + 0x68#64) + 0x38#64) (m := 8) (n := 0x2e8) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0xa8#64) (m := 0x20) (n := 0x2c8) (by decide),
    ptsToUninit_add (addr := (sp0 + 0xa8#64) + 0x20#64) (m := 8) (n := 0x2c0) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0xd0#64) (m := 8) (n := 0x2b8) (by decide),
    ptsToUninit_add (addr := (sp0 + 0xd0#64) + 8#64) (m := 8) (n := 0x2b0) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0xe0#64) (m := 8) (n := 0x2a8) (by decide),
    ptsToUninit_add (addr := (sp0 + 0xe0#64) + 8#64) (m := 8) (n := 0x2a0) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0xf0#64) (m := 8) (n := 0x298) (by decide),
    ptsToUninit_add (addr := (sp0 + 0xf0#64) + 8#64) (m := 8) (n := 0x290) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem bupd_sep {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans
    (Entails.trans (sepConj_mono h1 h2)
      (Entails.trans (Carbon.bupd_frame_r _ _) (Carbon.bupd_mono (Carbon.bupd_frame_l _ _))))
    (Entails.of_eq (bupd_trans _))

private theorem forget_vec_hdr24 (addr w0 w1 w2 : BitVec 64) :
    (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1 ∗ ptsToU64 (addr + 16#64) .full w2) ⊢
      |==> ptsToUninit addr 24 := by
  refine Entails.trans
    (bupd_sep (forget_u64 addr w0)
      (bupd_sep (forget_u64 (addr + 8#64) w1) (forget_u64 (addr + 16#64) w2)))
    (Carbon.bupd_mono (Entails.of_eq ?_))
  rw [show addr + 16#64 = (addr + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl,
    ← ptsToUninit_add (addr := addr + 8#64) (m := 8) (n := 8) (by decide),
    ← ptsToUninit_add (addr := addr) (m := 8) (n := 16) (by decide)]

private theorem merge_uninit_off {base : BitVec 64} {o1 o2 n1 n2 : Nat}
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsToUninit (base + BitVec.ofNat 64 o1) n1 ∗ ptsToUninit (base + BitVec.ofNat 64 o2) n2) =
      ptsToUninit (base + BitVec.ofNat 64 o1) (n1 + n2) := by
  have ha : (base + BitVec.ofNat 64 o1) + BitVec.ofNat 64 n1 = base + BitVec.ofNat 64 o2 := by
    subst ho; rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [← ha, ← ptsToUninit_add h64]

private theorem reclaim_pb_src48 (pbPtr : BitVec 64) (src48 : List (BitVec 8))
    (h48 : src48.length = 48) :
    (ptsToUninit pbPtr 0x60 ∗ ptsTo (pbPtr + 0x60#64) .full src48 ∗
      ptsToUninit (pbPtr + 0x90#64) 0x50) ⊢ |==> ptsToUninit pbPtr 0xe0 := by
  have h60 : ptsTo (pbPtr + 0x60#64) .full src48 ⊢ |==> ptsToUninit (pbPtr + 0x60#64) 0x30 := by
    simpa [h48] using ptsTo_uninit_of_full (pbPtr + 0x60#64) src48
  refine Entails.trans
    (bupd_sep (Carbon.bupd_intro _) (bupd_sep h60 (Carbon.bupd_intro _)))
    (Carbon.bupd_mono ?_)
  rw [merge_uninit_off (base := pbPtr) (o1 := 0x60) (o2 := 0x90) (n1 := 0x30) (n2 := 0x50),
    ← ptsToUninit_add (addr := pbPtr) (m := 0x60) (n := 0x80) (by decide)]
  exact Entails.rfl

private theorem reclaim_uc_err_gaps (sp0 wA0 : BitVec 64) :
    (ptsToUninit sp0 0x60 ∗ ptsToUninit (sp0 + 0x60#64) 8 ∗ ptsToUninit (sp0 + 0x68#64) 0x38 ∗
      ptsToU64 (sp0 + 0xa0#64) .full wA0 ∗ ptsToUninit (sp0 + 0xa8#64) 0x20 ∗
      ptsToUninit (sp0 + 0xc8#64) 8 ∗ ptsToUninit (sp0 + 0xd0#64) 8 ∗
      ptsToUninit (sp0 + 0xd8#64) 8 ∗ ptsToUninit (sp0 + 0xe8#64) 8 ∗
      ptsToUninit (sp0 + 0xf0#64) 8 ∗ ptsToUninit (sp0 + 0x100#64) 0x290 ∗
      ptsToUninit (sp0 + 0x390#64) 0x50) ⊢
    |==> (ptsToUninit sp0 0xe0 ∗ ptsToUninit (sp0 + 0xe8#64) 0x10 ∗
      ptsToUninit (sp0 + 0x100#64) 0x2e0) := by
  refine Entails.trans
    (bupd_sep (Carbon.bupd_intro _) (bupd_sep (Carbon.bupd_intro _)
      (bupd_sep (Carbon.bupd_intro _) (bupd_sep (forget_u64 _ _)
        (bupd_sep (Carbon.bupd_intro _) (bupd_sep (Carbon.bupd_intro _)
          (bupd_sep (Carbon.bupd_intro _) (bupd_sep (Carbon.bupd_intro _)
            (bupd_sep (Carbon.bupd_intro _) (bupd_sep (Carbon.bupd_intro _)
              (bupd_sep (Carbon.bupd_intro _) (Carbon.bupd_intro _))))))))))))
    (Carbon.bupd_mono ?_)
  rw [merge_uninit_off (base := sp0) (o1 := 0x100) (o2 := 0x390) (n1 := 0x290) (n2 := 0x50),
    ← sepConj_assoc (ptsToUninit (sp0 + 0xe8#64) 8),
    merge_uninit_off (base := sp0) (o1 := 0xe8) (o2 := 0xf0) (n1 := 8) (n2 := 8)]
  simp only [← sepConj_assoc]
  rw [← ptsToUninit_add (addr := sp0) (m := 0x60) (n := 8) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0x68) (n := 0x38) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0xa0) (n := 8) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0xa8) (n := 0x20) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0xc8) (n := 8) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0xd0) (n := 8) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0xd8) (n := 8) (by decide)]
  simp only [sepConj_assoc]; exact Entails.rfl

attribute [local irreducible] word64OfBytesLE word128OfBytesLE

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 16384 in
private theorem arm2_check_uc_0cf0 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {pa0 sa0 : Nat}
    (e : Arm2Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (wEnc0 w22 : BitVec 64) (src48 src32 : List (BitVec 8))
    (hdec_ok : match v.receivingCt1 with | none => True | some d => d.ptsNeeded = 0x1e0#32)
    (h48 : src48.length = 48) (h32 : src32.length = 32)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr)
    (hx21 : rb.x21 = (rb0.sp - 0x980#64) + 0x580#64)
    (hx22 : rb.x22 = w22) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0cf0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x390 ∗ OptUnchunkedEkSentPBOwn m.Block (sp0 + 0x390#64) .full v.uc ∗
        ptsToU64 (sp0 + 0x3e0#64) .full wEnc0 ∗ ptsTo (sp0 + 0x3e8#64) .full src48 ∗
        ptsToU64 (sp0 + 0x418#64) .full w22 ∗ ptsTo (sp0 + 0x420#64) .full src32 ∗
        ptsToUninit (sp0 + 0x440#64) 0x4d0 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        OptEncHeap m.Block v.sendingEk wEnc0 src48 ∗ OptDecHeap m.Block v.receivingCt1 w22 src32 ∗
        ptsToUninit pbPtr 0x60 ∗ ptsTo (pbPtr + 0x60#64) .full src48 ∗
        ptsToUninit (pbPtr + 0x90#64) 0x50 ∗ m.Heap pa0 sa0)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [OptUnchunkedEkSentPBOwn]
  let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16; have hsp0_bnd := e.hb.sp0_bound
  have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x21 := sp0 + 0x580#64, x22 := w22,
        x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx21 hx22 hx28 hx29 ⊢
    rw [hsp, hx19, hx21, hx22, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  have hsub : ctx ⊢ CodeAtomLoaded sub0cf0Atom (shiftStatesAt pl 0x0cf0#64) :=
    hcode.trans codeAtomLoaded_sub0cf0
  rw [← shiftStatesAt_addr pl (id := sub0cf0Atom.id) 0x0cf0#64 0x0000#64 0x0cf0#64]
  dsimp only [sp0] at *
  rcases huc : v.uc with _ | u
  · simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun tail72 => Reaches.mono_pre
      (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x390#64).toNat + 0x50 ≤ 2 ^ 64 ∧ tail72.length = 72⌝ ∗ _
        by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, ht72⟩ => ?_)
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      rcases hrc : v.receivingCt1 with _ | dpb
      · simp [States.from_pb, e.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
          hrc, huc, Bind.bind, Except.bind, Functor.map, Except.map]
      · have hp : dpb.ptsNeeded = 0x1e0#32 := by simpa [hrc] using hdec_ok
        have h480 : dpb.ptsNeeded.toNat = 480 := by rw [hp]; decide
        simp [States.from_pb, e.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
          CryptoVerification.LibsignalSpqrV1.CIPHERTEXT1_SIZE, hrc, h480, huc,
          Bind.bind, Except.bind, Functor.map, Except.map]
    sym_steps to 0x0008; sym_branch _hbr
    rw [shiftStatesAt_addr pl (id := sub0cf0Atom.id) 0x0cf0#64 0x0450#64 0x1140#64]; clear hsub
    sym_steps to 0x1144
    refine reaches_bupd_in
      (forget_optNiche_none ((rb0.sp - 0x980#64) + 0x390#64) vecNoneNicheWord tail72 0x50 (by decide) (by omega))
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (reclaim_pb_src48 pbPtr src48 h48) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x390 0x50 (by decide) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm2_err_1144 e _ .stateDecode wEnc0 w22 src48 src32 pa0 sa0 herr
        (Or.inl ⟨rfl, rfl⟩) h48 h32 (csStatesFrame_step (csStatesFrame_step hcsF _) _)
        rfl rfl rfl (by omega) (by omega))
      (by sep_perm)
  · dsimp only [UnchunkedEkSentPBOwn, OptProtoAuthenticatorOwn]
    refine Reaches.mono_pre
      (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x390#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun _ => ?_)
    refine open_byteVec_in m ((rb0.sp - 0x980#64) + 0x390#64) u.dk (by sep_frame; exact Entails.rfl)
      fun capDk ptrDk _ hdk_le hcDk63 hptrDk_ne hptrDk_bnd => ?_
    have vdk : VecProps ptrDk u.dk capDk := ⟨hdk_le, hcDk63, hptrDk_ne, hptrDk_bnd⟩
    have hcDk_ne_m1 : (BitVec.ofNat 64 capDk == vecNoneNicheWord) = false :=
      beq_false_of_ne (ofNat64_ne_nicheMinus1 hcDk63)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine reaches_rw_in (Entails.of_eq (split_stack_0cf0 (rb0.sp - 0x980#64)))
      (by sep_frame; exact Entails.rfl) ?_
    rcases hauth : u.auth with _ | a
    · simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun tail40 => Reaches.mono_pre
        (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x3a8#64).toNat + 0x30 ≤ 2 ^ 64 ∧ tail40.length = 40⌝ ∗ _
          by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun ⟨_, ht40⟩ => ?_)
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        rcases hrc : v.receivingCt1 with _ | dpb
        · simp [States.from_pb, e.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
            hrc, huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb, hauth,
            Bind.bind, Except.bind, Functor.map, Except.map]
        · have hp : dpb.ptsNeeded = 0x1e0#32 := by simpa [hrc] using hdec_ok
          have h480 : dpb.ptsNeeded.toNat = 480 := by rw [hp]; decide
          simp [States.from_pb, e.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
            CryptoVerification.LibsignalSpqrV1.CIPHERTEXT1_SIZE, hrc, h480, huc,
            CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb, hauth,
            Bind.bind, Except.bind, Functor.map, Except.map]
      have _h3b0_bnd : ((rb0.sp - 0x980#64) + 0x3b0#64).toNat + 40 ≤ 2 ^ 64 :=
        add_ofNat_bound hsp0_bnd (by decide)
      sym_steps to 0x0008; sym_branch hbr0
      · exfalso; rw [cmn_minus1_beq_iff] at hbr0; rw [hbr0] at hcDk_ne_m1; simp at hcDk_ne_m1
      · sym_steps to 0x0034; sym_branch hbr_dk
        · rw [shiftStatesAt_addr pl (id := sub0cf0Atom.id) 0x0cf0#64 0x0508#64 0x11f8#64]; clear hsub
          refine reaches_bupd_in (reclaim_ite_buf m ptrDk u.dk capDk hdk_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_vec_hdr24 ((rb0.sp - 0x980#64) + 0x390#64) (BitVec.ofNat 64 capDk) ptrDk (BitVec.ofNat 64 u.dk.length))
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_optNiche_none ((rb0.sp - 0x980#64) + 0x3a8#64) vecNoneNicheWord tail40 0x30 (by decide) (by omega))
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x3d8#64) u.epoch) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x390#64) 24 0x30 (by decide)
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x390#64) 0x48 8 (by decide)
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (reclaim_uc_err_gaps (rb0.sp - 0x980#64) (BitVec.ofNat 64 u.dk.length))
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (reclaim_pb_src48 pbPtr src48 h48) (by sep_frame; exact Entails.rfl) ?_
          have hw_triv : emp ⊢ (⌜vecNoneNicheWord = vecNoneNicheWord⌝ : SepProp) := Carbon.pure_intro rfl
          exact jump_join (arm2_err_11f8 e _ ptrDk vecNoneNicheWord _ _ _ wEnc0 w22 capDk src48 src32 none
              herr hcDk63 hptrDk_ne h48 h32 (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl)
            (by dsimp only; sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [hw_triv]; sep_perm)
        · sym_steps to 0x003c; sym_branch _hbr_auth
          rw [shiftStatesAt_addr pl (id := sub0cf0Atom.id) 0x0cf0#64 0x0538#64 0x1228#64]; clear hsub
          refine reaches_bupd_in (reclaim_ite_buf m ptrDk u.dk capDk hdk_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_vec_hdr24 ((rb0.sp - 0x980#64) + 0x390#64) (BitVec.ofNat 64 capDk) ptrDk (BitVec.ofNat 64 u.dk.length))
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_optNiche_none ((rb0.sp - 0x980#64) + 0x3a8#64) vecNoneNicheWord tail40 0x30 (by decide) (by omega))
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x3d8#64) u.epoch) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x390#64) 24 0x30 (by decide)
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x390#64) 0x48 8 (by decide)
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (reclaim_uc_err_gaps (rb0.sp - 0x980#64) (BitVec.ofNat 64 u.dk.length))
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (reclaim_pb_src48 pbPtr src48 h48) (by sep_frame; exact Entails.rfl) ?_
          exact jump_join (arm2_err_1228 e _ ptrDk wEnc0 w22 capDk src48 src32 herr hcDk63 hptrDk_ne
              h48 h32 (csStatesFrame_step hcsF _) rfl rfl rfl rfl)
            (by sep_perm)
    · have hmax := e.hb.hmax
      simp only [StatesFromPbBase.V1StateAuthMaxOk, e.hpb, huc, StatesFromPbBase.OptAuthMaxOk, hauth] at hmax
      rcases hmax with ⟨hrk_max, hmk_max⟩
      dsimp only [ProtoAuthenticatorOwn]
      refine Reaches.mono_pre
        (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x3a8#64).toNat + 48 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun _ => ?_)
      refine open_byteVec_in m ((rb0.sp - 0x980#64) + 0x3a8#64) a.rootKey (by sep_frame; exact Entails.rfl)
        fun capRk ptrRk _ hrk_le hcRk63 hptrRk_ne hptrRk_bnd => ?_
      refine open_byteVec_in m (((rb0.sp - 0x980#64) + 0x3a8#64) + 24#64) a.macKey (by sep_frame; exact Entails.rfl)
        fun capMk ptrMk _ hmk_le hcMk63 hptrMk_ne hptrMk_bnd => ?_
      have vrk : VecProps ptrRk a.rootKey capRk := ⟨hrk_le, hcRk63, hptrRk_ne, hptrRk_bnd⟩
      have vmk : VecProps ptrMk a.macKey capMk := ⟨hmk_le, hcMk63, hptrMk_ne, hptrMk_bnd⟩
      have hcRk_ne_m1 : (BitVec.ofNat 64 capRk == vecNoneNicheWord) = false :=
        beq_false_of_ne (ofNat64_ne_nicheMinus1 hcRk63)
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      sym_steps to 0x0008; sym_branch hbr0
      · exfalso; rw [cmn_minus1_beq_iff] at hbr0; rw [hbr0] at hcDk_ne_m1; simp at hcDk_ne_m1
      · sym_steps to 0x0034; sym_branch hbr_dk
        · rw [shiftStatesAt_addr pl (id := sub0cf0Atom.id) 0x0cf0#64 0x0508#64 0x11f8#64]; clear hsub
          have hdk_ne : u.dk.length ≠ 2400 := by
            intro heq; rw [heq] at hbr_dk; simp at hbr_dk
          have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
            rcases hrc : v.receivingCt1 with _ | dpb
            · simp [States.from_pb, e.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
                hrc, huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb,
                CryptoVerification.LibsignalSpqrV1.DECAPSULATION_KEY_SIZE, hdk_ne,
                Bind.bind, Except.bind, Functor.map, Except.map]
            · have hp : dpb.ptsNeeded = 0x1e0#32 := by simpa [hrc] using hdec_ok
              have h480 : dpb.ptsNeeded.toNat = 480 := by rw [hp]; decide
              simp [States.from_pb, e.hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
                CryptoVerification.LibsignalSpqrV1.CIPHERTEXT1_SIZE, hrc, h480, huc,
                CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb,
                CryptoVerification.LibsignalSpqrV1.DECAPSULATION_KEY_SIZE, hdk_ne,
                Bind.bind, Except.bind, Functor.map, Except.map]
          refine reaches_bupd_in (reclaim_ite_buf m ptrDk u.dk capDk hdk_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (reclaim_ite_buf m ptrRk a.rootKey capRk hrk_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (reclaim_ite_buf m ptrMk a.macKey capMk hmk_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_vec_hdr24 ((rb0.sp - 0x980#64) + 0x390#64) (BitVec.ofNat 64 capDk) ptrDk (BitVec.ofNat 64 u.dk.length))
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_vec_hdr24 ((rb0.sp - 0x980#64) + 0x3a8#64) (BitVec.ofNat 64 capRk) ptrRk (BitVec.ofNat 64 a.rootKey.length))
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_vec_hdr24 ((rb0.sp - 0x980#64) + 0x3c0#64) (BitVec.ofNat 64 capMk) ptrMk (BitVec.ofNat 64 a.macKey.length))
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x3d8#64) u.epoch) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x390#64) 24 24 (by decide)
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x390#64) 48 24 (by decide)
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x390#64) 72 8 (by decide)
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (reclaim_uc_err_gaps (rb0.sp - 0x980#64) (BitVec.ofNat 64 u.dk.length))
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (reclaim_pb_src48 pbPtr src48 h48) (by sep_frame; exact Entails.rfl) ?_
          have hauth_pkg :
              ((if capRk = 0 then emp else ptsToUninit ptrRk capRk ∗ m.Block ptrRk capRk) ∗
                (if capMk = 0 then emp else ptsToUninit ptrMk capMk ∗ m.Block ptrMk capMk)) ⊢
              ∃ₛ cr cm : Nat,
                ⌜cr < 2 ^ 63 ∧ BitVec.ofNat 64 capRk = BitVec.ofNat 64 cr ∧ ptrRk ≠ 0#64 ∧
                  cm < 2 ^ 63 ∧ BitVec.ofNat 64 capMk = BitVec.ofNat 64 cm ∧ ptrMk ≠ 0#64⌝ ∗
                (if cr = 0 then emp else ptsToUninit ptrRk cr ∗ m.Block ptrRk cr) ∗
                (if cm = 0 then emp else ptsToUninit ptrMk cm ∗ m.Block ptrMk cm) := by
            refine Entails.trans ?_ (sepExists_intro _ capRk)
            refine Entails.trans ?_ (sepExists_intro _ capMk)
            exact pure_sepConj_intro_left ⟨hcRk63, rfl, hptrRk_ne, hcMk63, rfl, hptrMk_ne⟩ Entails.rfl
          refine reaches_rw_in hauth_pkg (by sep_frame; exact Entails.rfl) ?_
          exact jump_join (arm2_err_11f8 e _ ptrDk (BitVec.ofNat 64 capRk) ptrRk
              (BitVec.ofNat 64 capMk) ptrMk wEnc0 w22 capDk src48 src32 (some a)
              herr hcDk63 hptrDk_ne h48 h32 (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl)
            (by dsimp only; sep_perm)
        · have hdk_len : u.dk.length = 2400 := by
            have hbv : BitVec.ofNat 64 u.dk.length = 0x960#64 := by simpa using hbr_dk
            have hnat := congrArg BitVec.toNat hbv
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnat
            exact hnat
          have ae : Arm2AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 src32 pa0 sa0 :=
            ⟨e, hdec_ok, huc, hdk_len, hauth, hrk_max, hmk_max, h48, h32⟩
          sym_steps to 0x003c; sym_branch hbr_auth
          · exfalso; rw [cmn_minus1_beq_iff] at hbr_auth; rw [hbr_auth] at hcRk_ne_m1; simp at hcRk_ne_m1
          · sym_steps to 0x005c
            rw [shiftStatesAt_addr pl (id := sub0cf0Atom.id) 0x0cf0#64 0x005c#64 0x0d4c#64]; clear hsub
            refine reaches_bupd_in (forget_vec_hdr24 ((rb0.sp - 0x980#64) + 0x390#64) (BitVec.ofNat 64 capDk) ptrDk (BitVec.ofNat 64 u.dk.length))
              (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
            refine reaches_bupd_in (forget_vec_hdr24 ((rb0.sp - 0x980#64) + 0x3a8#64) (BitVec.ofNat 64 capRk) ptrRk (BitVec.ofNat 64 a.rootKey.length))
              (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
            refine reaches_bupd_in (forget_vec_hdr24 ((rb0.sp - 0x980#64) + 0x3c0#64) (BitVec.ofNat 64 capMk) ptrMk (BitVec.ofNat 64 a.macKey.length))
              (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
            refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x3d8#64) u.epoch) (by sep_frame; exact Entails.rfl) ?_
            refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x100#64) 0x290 24 (by decide)
              (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
            refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x100#64) 0x2a8 24 (by decide)
              (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
            refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x100#64) 0x2c0 24 (by decide)
              (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
            refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x100#64) 0x2d8 8 (by decide)
              (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
            exact jump_join (arm2_clone_rk_0d4c ae _ ptrRk ptrMk ptrDk wEnc0 w22 capRk capMk capDk
                vrk vmk vdk (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
              (by dsimp only [IteBuf]; sep_perm)

/-! ## 2. Top-Level Entry `0x01dc` (`exec_arm2_headerSent`) -/

private theorem split_stack_01dc (sp0 : BitVec 64) :
    ptsToUninit sp0 0x910 =
    (ptsToUninit sp0 0x390 ∗
      ptsToUninit (sp0 + 0x390#64) 32 ∗ ptsToUninit (sp0 + 0x3b0#64) 32 ∗
      ptsToUninit (sp0 + 0x3d0#64) 32 ∗ ptsToUninit (sp0 + 0x3f0#64) 32 ∗
      ptsToUninit (sp0 + 0x410#64) 16 ∗ ptsToUninit (sp0 + 0x420#64) 16 ∗
      ptsToUninit (sp0 + 0x430#64) 16 ∗ ptsToUninit (sp0 + 0x440#64) 0x4d0) := by
  rw [ptsToUninit_add (addr := sp0) (m := 0x390) (n := 0x580) (by decide),
    ptsToUninit_add (addr := sp0 + 0x390#64) (m := 32) (n := 0x560) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x3b0#64) (m := 32) (n := 0x540) (by decide),
    ptsToUninit_add (addr := (sp0 + 0x3b0#64) + 32#64) (m := 32) (n := 0x520) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x3f0#64) (m := 32) (n := 0x500) (by decide),
    ptsToUninit_add (addr := (sp0 + 0x3f0#64) + 32#64) (m := 16) (n := 0x4f0) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x420#64) (m := 16) (n := 0x4e0) (by decide),
    ptsToUninit_add (addr := (sp0 + 0x420#64) + 16#64) (m := 16) (n := 0x4d0) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 16384 in
/-- Jump-table Arm `2` (`0x01dc`, `Some(InnerState::HeaderSent(v))`, 399 arm-local insns). -/
theorem exec_arm2_headerSent {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.HeaderSent)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hr : ArmEntryRegs rb0 rb pbPtr sretPtr)
    (hpb : pb.innerState = some (.headerSent v)) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x01dc#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToUninit pbPtr 8 ∗
        ChunkedHeaderSentPBOwn m.Block (pbPtr + 8#64) .full v ∗
        ptsToUninit (pbPtr + 0xb8#64) 40 ∗
        m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  let sp0 := rb0.sp - 0x980#64
  have env : Arm2Env deps rb0 pbPtr sretPtr pb v physAvail slotsAvail := ⟨hpl, hcode, hb, hpb⟩
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound; have hpb_bnd := hb.hpb_bnd
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x21 := sp0 + 0x580#64,
        x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    have hsp := hr.hsp; have hx19 := hr.hx19; have hx21 := hr.hx21
    have hx28 := hr.hx28; have hx29 := hr.hx29
    cases rb; dsimp only [sp0] at hsp hx19 hx21 hx28 hx29 ⊢
    rw [hsp, hx19, hx21, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [ChunkedHeaderSentPBOwn]
  refine Reaches.mono_pre (show _ ⊢ ⌜(pbPtr + 8#64).toNat + 0xb0 ≤ 2 ^ 64⌝ ∗ _
      by sep_frame; exact Entails.rfl) (Reaches.pure_left fun _ => ?_)
  refine reaches_rw_in (unpack_optUcEkPB m.Block (pbPtr + 8#64) v.uc)
    (by sep_frame; exact Entails.rfl) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun uc80 =>
    Reaches.mono_pre
      (show _ ⊢ ⌜(pbPtr + 8#64).toNat + 0x50 ≤ 2 ^ 64 ∧ uc80.length = 80⌝ ∗ _
        by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, h80⟩ => ?_)
  refine reaches_rw_in (unpack_optPolyEncPB m.Block ((pbPtr + 8#64) + 0x50#64) v.sendingEk)
    (by sep_frame; exact Entails.rfl) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun wEnc0 => Reaches.exists_left fun src48 =>
    Reaches.mono_pre
      (show _ ⊢ ⌜((pbPtr + 8#64) + 0x50#64).toNat + 0x38 ≤ 2 ^ 64 ∧ src48.length = 48⌝ ∗ _
        by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, h48⟩ => ?_)
  refine reaches_rw_in (unpack_optPolyDecPB m.Block ((pbPtr + 8#64) + 0x88#64) v.receivingCt1)
    (by sep_frame; exact Entails.rfl) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun w22 => Reaches.exists_left fun src32 =>
    Reaches.mono_pre
      (show _ ⊢ ⌜((pbPtr + 8#64) + 0x88#64).toNat + 0x28 ≤ 2 ^ 64 ∧ src32.length = 32⌝ ∗ _
        by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, h32⟩ => ?_)
  set pb176 := uc80 ++ (leBytes64 wEnc0 ++ (src48 ++ (leBytes64 w22 ++ src32)))
  have h176 : pb176.length = 176 := by simp [pb176, h80, h48, h32]
  have hpb_merge :
      (ptsTo (pbPtr + 8#64) .full uc80 ∗
        ptsToU64 (pbPtr + 0x58#64) .full wEnc0 ∗
        ptsTo (pbPtr + 0x60#64) .full src48 ∗
        ptsToU64 (pbPtr + 0x90#64) .full w22 ∗
        ptsTo (pbPtr + 0x98#64) .full src32) =
      ptsTo (pbPtr + 8#64) .full pb176 := by
    change (ptsTo (pbPtr + BitVec.ofNat 64 0x08) .full uc80 ∗
      ptsTo (pbPtr + BitVec.ofNat 64 0x58) .full (leBytes64 wEnc0) ∗
      ptsTo (pbPtr + BitVec.ofNat 64 0x60) .full src48 ∗
      ptsTo (pbPtr + BitVec.ofNat 64 0x90) .full (leBytes64 w22) ∗
      ptsTo (pbPtr + BitVec.ofNat 64 0x98) .full src32) = _
    rw [merge_pts_off (o1 := 0x90) (o2 := 0x98) (n1 := 8) (n2 := 32) _ _ (leBytes64_length _) h32,
      merge_pts_off (o1 := 0x60) (o2 := 0x90) (n1 := 48) (n2 := 40) _ _ h48 (by simp [h32]),
      merge_pts_off (o1 := 0x58) (o2 := 0x60) (n1 := 8) (n2 := 88) _ _ (leBytes64_length _) (by simp [h48, h32]),
      merge_pts_off (o1 := 0x08) (o2 := 0x58) (n1 := 80) (n2 := 96) _ _ h80 (by simp [h48, h32])]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_rw_in (Entails.of_eq hpb_merge) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_rw_in (Entails.of_eq (split_stack_01dc sp0)) (by sep_frame; exact Entails.rfl) ?_
  have _hp8_bnd : (pbPtr + 8#64).toNat + 176 ≤ 2 ^ 64 := add_ofNat_bound hpb_bnd (by decide)
  have _h410_bnd : (sp0 + 0x410#64).toNat + 16 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have _h430_bnd : (sp0 + 0x430#64).toNat + 16 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hsub : ctx ⊢ CodeAtomLoaded sub01dcAtom (shiftStatesAt pl 0x01dc#64) :=
    hcode.trans codeAtomLoaded_sub01dc
  rw [← shiftStatesAt_addr pl (id := sub01dcAtom.id) 0x01dc#64 0x0000#64 0x01dc#64]
  dsimp only [sp0] at *
  sym_steps to 0x0050
  have hle128_hi : ∀ q : BitVec 128,
      BitVec.extractLsb' 64 64 q = word64OfBytesLE (readSlice (leBytes128 q) 8 8) 0 := by
    intro q
    have h8 : readSlice (leBytes128 q) 8 8 = leBytes64 (BitVec.extractLsb' 64 64 q) := by
      unfold leBytes128 readSlice
      rw [List.drop_append_of_le_length (by rw [leBytes64_length]),
        List.drop_eq_nil_of_le (by rw [leBytes64_length]),
        List.nil_append, List.take_of_length_le (by rw [leBytes64_length])]
    rw [h8, Carbon.Pure.word64OfBytesLE_leBytes64]
  have hx22_eq :
      BitVec.extractLsb' 64 64 (word128OfBytesLE (readSlice pb176 0x80 16) 0) = w22 := by
    rw [hle128_hi, leBytes128_word128_readSlice16 pb176 0x80 (by omega)]
    have hr : readSlice (readSlice pb176 0x80 16) 8 8 = leBytes64 w22 := by
      have hd136 : pb176.drop 136 = leBytes64 w22 ++ src32 := by
        dsimp only [pb176]
        have hprefix : uc80 ++ (leBytes64 wEnc0 ++ (src48 ++ (leBytes64 w22 ++ src32))) =
            (uc80 ++ leBytes64 wEnc0 ++ src48) ++ (leBytes64 w22 ++ src32) := by
          simp [List.append_assoc]
        have hplen : (uc80 ++ leBytes64 wEnc0 ++ src48).length = 136 := by simp [h80, h48]
        rw [hprefix, List.drop_append_of_le_length (Nat.le_of_eq hplen.symm),
          List.drop_eq_nil_of_le (Nat.le_of_eq hplen), List.nil_append]
      unfold readSlice
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by decide), List.drop_drop,
        show (0x80 : Nat) + 8 = 136 by decide, hd136,
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    rw [hr, Carbon.Pure.word64OfBytesLE_leBytes64]
  have hstack_pb :
      (ptsTo ((rb0.sp - 0x980#64) + 0x390#64) .full
          (leBytes128 (word128OfBytesLE (readSlice pb176 0x00 16) 0) ++
            leBytes128 (word128OfBytesLE (readSlice pb176 0x10 16) 0)) ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x3b0#64) .full
          (leBytes128 (word128OfBytesLE (readSlice pb176 0x20 16) 0) ++
            leBytes128 (word128OfBytesLE (readSlice pb176 0x30 16) 0)) ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x3d0#64) .full
          (leBytes128 (word128OfBytesLE (readSlice pb176 0x40 16) 0) ++
            leBytes128 (word128OfBytesLE (readSlice pb176 0x50 16) 0)) ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x3f0#64) .full
          (leBytes128 (word128OfBytesLE (readSlice pb176 0x60 16) 0) ++
            leBytes128 (word128OfBytesLE (readSlice pb176 0x70 16) 0)) ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x410#64) .full
          (leBytes128 (word128OfBytesLE (readSlice pb176 0x80 16) 0)) ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x420#64) .full
          (leBytes128 (word128OfBytesLE (readSlice pb176 0x90 16) 0)) ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x430#64) .full
          (leBytes128 (word128OfBytesLE (readSlice pb176 0xa0 16) 0))) =
      (ptsTo ((rb0.sp - 0x980#64) + 0x390#64) .full uc80 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0x3e0#64) .full wEnc0 ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x3e8#64) .full src48 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0x418#64) .full w22 ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x420#64) .full src32) := by
    rw [leBytes128_word128_readSlice16 pb176 0x00 (by omega),
      leBytes128_word128_readSlice16 pb176 0x10 (by omega),
      leBytes128_word128_readSlice16 pb176 0x20 (by omega),
      leBytes128_word128_readSlice16 pb176 0x30 (by omega),
      leBytes128_word128_readSlice16 pb176 0x40 (by omega),
      leBytes128_word128_readSlice16 pb176 0x50 (by omega),
      leBytes128_word128_readSlice16 pb176 0x60 (by omega),
      leBytes128_word128_readSlice16 pb176 0x70 (by omega),
      leBytes128_word128_readSlice16 pb176 0x80 (by omega),
      leBytes128_word128_readSlice16 pb176 0x90 (by omega),
      leBytes128_word128_readSlice16 pb176 0xa0 (by omega),
      readSlice_adj_append pb176 0x00 16 16 (by omega),
      readSlice_adj_append pb176 0x20 16 16 (by omega),
      readSlice_adj_append pb176 0x40 16 16 (by omega),
      readSlice_adj_append pb176 0x60 16 16 (by omega)]
    conv_lhs => simp only [← sepConj_assoc]
    rw [merge_pts_off (o1 := 0x390) (o2 := 0x3b0) (n1 := 32) (n2 := 32) _ _
          (readSlice_length (by omega)) (readSlice_length (by omega)),
        readSlice_adj_append pb176 0 32 32 (by omega),
        merge_pts_off (o1 := 0x390) (o2 := 0x3d0) (n1 := 64) (n2 := 32) _ _
          (readSlice_length (by omega)) (readSlice_length (by omega)),
        readSlice_adj_append pb176 0 64 32 (by omega),
        merge_pts_off (o1 := 0x390) (o2 := 0x3f0) (n1 := 96) (n2 := 32) _ _
          (readSlice_length (by omega)) (readSlice_length (by omega)),
        readSlice_adj_append pb176 0 96 32 (by omega),
        merge_pts_off (o1 := 0x390) (o2 := 0x410) (n1 := 128) (n2 := 16) _ _
          (readSlice_length (by omega)) (readSlice_length (by omega)),
        readSlice_adj_append pb176 0 128 16 (by omega),
        merge_pts_off (o1 := 0x390) (o2 := 0x420) (n1 := 144) (n2 := 16) _ _
          (readSlice_length (by omega)) (readSlice_length (by omega)),
        readSlice_adj_append pb176 0 144 16 (by omega),
        merge_pts_off (o1 := 0x390) (o2 := 0x430) (n1 := 160) (n2 := 16) _ _
          (readSlice_length (by omega)) (readSlice_length (by omega)),
        readSlice_adj_append pb176 0 160 16 (by omega),
        show readSlice pb176 0 176 = pb176 by
          change List.take 176 (List.drop 0 pb176) = pb176
          rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq h176)]]
    symm
    change (ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x390) .full uc80 ∗
      ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x3e0) .full (leBytes64 wEnc0) ∗
      ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x3e8) .full src48 ∗
      ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x418) .full (leBytes64 w22) ∗
      ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x420) .full src32) = _
    rw [merge_pts_off (o1 := 0x418) (o2 := 0x420) (n1 := 8) (n2 := 32) _ _ (leBytes64_length _) h32,
      merge_pts_off (o1 := 0x3e8) (o2 := 0x418) (n1 := 48) (n2 := 40) _ _ h48 (by simp [h32]),
      merge_pts_off (o1 := 0x3e0) (o2 := 0x3e8) (n1 := 8) (n2 := 88) _ _ (leBytes64_length _) (by simp [h48, h32]),
      merge_pts_off (o1 := 0x390) (o2 := 0x3e0) (n1 := 80) (n2 := 96) _ _ h80 (by simp [h48, h32])]
  conv in regsOwn _ => rw [hx22_eq]
  refine reaches_rw_in (Entails.of_eq hstack_pb) (by sep_frame; exact Entails.rfl) ?_
  have h390_50 : ((rb0.sp - 0x980#64) + 0x390#64).toNat + 0x50 ≤ 2 ^ 64 :=
    add_ofNat_bound hsp0_bnd (by decide)
  refine reaches_rw_in (repack_optUcEkPB m.Block ((rb0.sp - 0x980#64) + 0x390#64) v.uc uc80 h390_50)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_rw_in (Entails.of_eq hpb_merge.symm) (by sep_frame; exact Entails.rfl) ?_
  have hun80 : ptsTo (pbPtr + 8#64) .full uc80 ⊢ |==> ptsToUninit (pbPtr + 8#64) 80 := by
    simpa [h80] using ptsTo_uninit_of_full (pbPtr + 8#64) uc80
  have hun32 : ptsTo (pbPtr + 0x98#64) .full src32 ⊢ |==> ptsToUninit (pbPtr + 0x98#64) 32 := by
    simpa [h32] using ptsTo_uninit_of_full (pbPtr + 0x98#64) src32
  refine reaches_bupd_in hun80 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (pbPtr + 0x58#64) wEnc0) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (pbPtr + 0x90#64) w22) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in hun32 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in pbPtr 8 80 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in pbPtr 0x58 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (pbPtr + 0x90#64) 8 32 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (pbPtr + 0x90#64) 40 40 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  rcases hdec : v.receivingCt1 with _ | dpb
  · dsimp only [OptDecHeap]
    refine Reaches.mono_pre (show _ ⊢ ⌜w22 = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun hw22 => ?_)
    subst hw22
    sym_branch _hbr
    rw [shiftStatesAt_addr pl (id := sub01dcAtom.id) 0x01dc#64 0x0b14#64 0x0cf0#64]; clear hsub
    exact jump_join (arm2_check_uc_0cf0 env _ wEnc0 vecNoneNicheWord src48 src32
        (by simp [hdec]) h48 h32 (csStatesFrame_step hr.csF _) rfl rfl rfl rfl rfl rfl)
      (Entails.trans
        (pure_sepConj_intro_left (φ := vecNoneNicheWord = vecNoneNicheWord) rfl Entails.rfl)
        (by rw [hdec]; dsimp only [OptDecHeap]; simp only [Nat.reduceAdd]; sep_perm))
  · refine reaches_rw_in (optDec_some_pure m.Block dpb w22 src32) (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre
      (show _ ⊢ ⌜∃ cap0 : Nat, cap0 < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 cap0 ∧
        word32OfBytesLE (readSlice src32 16 4) 0 = dpb.ptsNeeded⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨capDec0, hcDec63, hw22, hpts32⟩ => ?_)
    have hw22_ne : (w22 == vecNoneNicheWord) = false := by
      rw [hw22]; exact beq_false_of_ne (ofNat64_ne_nicheMinus1 hcDec63)
    have _h420_bnd : ((rb0.sp - 0x980#64) + 0x420#64).toNat + 32 ≤ 2 ^ 64 :=
      add_ofNat_bound hsp0_bnd (by decide)
    sym_branch hbr
    · exfalso; rw [cmn_minus1_beq_iff] at hbr; rw [hbr] at hw22_ne; simp at hw22_ne
    · sym_steps to 0x005c; sym_branch hbr_pts
      · rw [shiftStatesAt_addr pl (id := sub01dcAtom.id) 0x01dc#64 0x0b14#64 0x0cf0#64]; clear hsub
        have hpts_eq : dpb.ptsNeeded = 0x1e0#32 := by
          rw [hpts32] at hbr_pts; exact eq_of_beq hbr_pts
        exact jump_join (arm2_check_uc_0cf0 env _ wEnc0 w22 src48 src32
            (by simp [hdec, hpts_eq]) h48 h32 (csStatesFrame_step hr.csF _) rfl rfl rfl rfl rfl rfl)
          (by rw [hdec]; simp only [Nat.reduceAdd]; sep_perm)
      · rw [shiftStatesAt_addr pl (id := sub01dcAtom.id) 0x01dc#64 0x0060#64 0x023c#64]; clear hsub
        have hpts_ne : dpb.ptsNeeded.toNat ≠ 480 := by
          rw [hpts32] at hbr_pts
          intro h480
          have hbv : dpb.ptsNeeded = 0x1e0#32 := BitVec.eq_of_toNat_eq (by rw [h480]; rfl)
          rw [hbv] at hbr_pts; simp at hbr_pts
        have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode) := by
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
            hdec, CryptoVerification.LibsignalSpqrV1.CIPHERTEXT1_SIZE, hpts_ne,
            Bind.bind, Except.bind, Functor.map, Except.map]
        refine reaches_bupd_in (reclaim_pb_src48 pbPtr src48 h48) (by sep_frame; exact Entails.rfl) ?_
        exact jump_join (arm2_err_023c env _ wEnc0 w22 src48 src32 herr h48 h32
            (csStatesFrame_step hr.csF _) rfl rfl rfl)
          (by rw [hdec]; sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm2
