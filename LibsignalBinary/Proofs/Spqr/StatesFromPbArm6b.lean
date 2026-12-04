/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbDrop
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 6b: Unpacking & Pre-Clone Error Drops (`StatesFromPbArm6b`)

Proves `pbPtr` unpacking/cleanup combinators and pre-clone error drop paths (`0x2808`, `0x11f0`,
`0x12a4`, `0x1244`, `0x0624`, `0x05cc`) for Arm `6` (`HeaderReceived`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm6b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU64
  ptsToUninit regsOwn StackBelow Reaches ptsTo_nil ptsTo_append emp_sepConj sepConj_mono
  sepConj_mono_right sepExists_sepConj_left sepExists_sepConj_right bupd_intro bupd_mono
  bupd_trans bupd_frame_l bupd_frame_r ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolynomialDecoder V1State States
  spqrPolyApi spqrAuthApi pbToProtoPolyDecoder)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecSliceOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbPlacement
  SpqrStatesFromPbDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_ok add_ofNat_bound ofNat64_ne_nicheMinus1)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (pure_sepConj_eq_exists reaches_bupd_in
  reaches_rw_in reaches_merge_uninit_in forget_u64 reclaim_ite_buf cbz_zero_of_lt cbz_ne_zero
  cmn_minus1_beq_iff jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed CsStatesFrame StatesCalleeSavedSlots StatesPostGoal
  csStatesFrame_step csStatesFrame_call spqrErrWitness_of_tag_stateDecode spqrErrWitness_msgDecode)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryBounds materialize_u64_in)
open LibsignalBinary.Proofs.Spqr.StatesFromPbDrop (exec_drop_nested_2814
  exec_drop_nested_280c_none exec_drop_nested_280c_some)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

section Arm6b
variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}

/-! ## 1. Unpacking, `pbPtr` (`15` Words) Cleanup, & `RecvEkDropOwn` -/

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
theorem open_9u64_in {pc : BitVec 64} {rb : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 72) (hperm : P ⊢ ptsTo addr .full bs ∗ R)
    (hk : ∀ w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 64, Reaches onExit pc (ctx ∗ regsOwn rb ∗
      (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1 ∗ ptsToU64 (addr + 16#64) .full w2 ∗
        ptsToU64 (addr + 24#64) .full w3 ∗ ptsToU64 (addr + 32#64) .full w4 ∗
        ptsToU64 (addr + 40#64) .full w5 ∗ ptsToU64 (addr + 48#64) .full w6 ∗
        ptsToU64 (addr + 56#64) .full w7 ∗ ptsToU64 (addr + 64#64) .full w8) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  have hsp : ptsTo addr .full bs = (ptsTo addr .full (bs.take 32) ∗ ptsTo (addr + 32#64) .full (bs.drop 32)) := by
    conv_lhs => rw [← List.take_append_drop 32 bs]
    rw [ptsTo_append (by simp [List.length_take, List.length_drop, hlen]),
      show (bs.take 32).length = 32 by simp [List.length_take, hlen]]
  refine reaches_rw_in (Entails.of_eq hsp) hperm ?_
  refine open_4u64_in addr (bs.take 32) (by simp [List.length_take, hlen])
    (by sep_frame; exact Entails.rfl) fun w0 w1 w2 w3 => ?_
  refine open_5u64_in (addr + 32#64) (bs.drop 32) (by simp [List.length_drop, hlen])
    (by sep_frame; exact Entails.rfl) fun w4 w5 w6 w7 w8 => ?_
  exact jump_join (hk w0 w1 w2 w3 w4 w5 w6 w7 w8)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm)

private theorem bupd_join_u64 (base : BitVec 64) {Q : SepProp} (o n m1 : Nat) (w : BitVec 64)
    (hq : Q ⊢ |==> ptsToUninit (base + BitVec.ofNat 64 (o + 8)) n)
    (hm : 8 + n = m1 := by decide) (h64 : m1 ≤ 2 ^ 64 := by decide) :
    (ptsToU64 (base + BitVec.ofNat 64 o) .full w ∗ Q) ⊢ |==> ptsToUninit (base + BitVec.ofNat 64 o) m1 := by
  subst hm
  have h2 : (base + BitVec.ofNat 64 o) + 8#64 = base + BitVec.ofNat 64 (o + 8) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [← h2] at hq
  exact Entails.trans (sepConj_mono (forget_u64 _ w) hq) (Entails.trans (bupd_frame_r _ _)
    (Entails.trans (bupd_mono (bupd_frame_l _ _))
      (Entails.trans (Entails.of_eq (bupd_trans _)) (bupd_mono (Entails.of_eq (ptsToUninit_add h64).symm)))))

omit [SepPersistent ctx] in
theorem forget_pb15 {pc : BitVec 64} {rb : MachineRegs} {P R : SepProp}
    {post : BitVec 64 → SepProp} (pbPtr : BitVec 64)
    (w08 w10 w18 w20 w28 w30 w38 w40 w48 w50 w58 w60 w68 w70 w78 : BitVec 64)
    (hperm : P ⊢ (ptsToUninit pbPtr 8 ∗ ptsToU64 (pbPtr + 8#64) .full w08 ∗
      (ptsToU64 (pbPtr + 0x10#64) .full w10 ∗ (ptsToU64 (pbPtr + 0x18#64) .full w18 ∗
        (ptsToU64 (pbPtr + 0x20#64) .full w20 ∗ (ptsToU64 (pbPtr + 0x28#64) .full w28 ∗
          (ptsToU64 (pbPtr + 0x30#64) .full w30 ∗ (ptsToU64 (pbPtr + 0x38#64) .full w38 ∗
            (ptsToU64 (pbPtr + 0x40#64) .full w40 ∗ (ptsToU64 (pbPtr + 0x48#64) .full w48 ∗
              (ptsToU64 (pbPtr + 0x50#64) .full w50 ∗ (ptsToU64 (pbPtr + 0x58#64) .full w58 ∗
                (ptsToU64 (pbPtr + 0x60#64) .full w60 ∗ (ptsToU64 (pbPtr + 0x68#64) .full w68 ∗
                  (ptsToU64 (pbPtr + 0x70#64) .full w70 ∗
                    (ptsToU64 (pbPtr + 0x78#64) .full w78 ∗ ptsToUninit (pbPtr + 0x80#64) 96))))))))))))))) ∗ R)
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsToUninit pbPtr 0xe0 ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  have j := bupd_join_u64 pbPtr 0x78 96 104 w78 (bupd_intro _)
  have j := bupd_join_u64 pbPtr 0x70 104 112 w70 j; have j := bupd_join_u64 pbPtr 0x68 112 120 w68 j
  have j := bupd_join_u64 pbPtr 0x60 120 128 w60 j; have j := bupd_join_u64 pbPtr 0x58 128 136 w58 j
  have j := bupd_join_u64 pbPtr 0x50 136 144 w50 j; have j := bupd_join_u64 pbPtr 0x48 144 152 w48 j
  have j := bupd_join_u64 pbPtr 0x40 152 160 w40 j; have j := bupd_join_u64 pbPtr 0x38 160 168 w38 j
  have j := bupd_join_u64 pbPtr 0x30 168 176 w30 j; have j := bupd_join_u64 pbPtr 0x28 176 184 w28 j
  have j := bupd_join_u64 pbPtr 0x20 184 192 w20 j; have j := bupd_join_u64 pbPtr 0x18 192 200 w18 j
  have j := bupd_join_u64 pbPtr 0x10 200 208 w10 j; have j := bupd_join_u64 pbPtr 0x08 208 0xd8 w08 j
  have hall : (ptsToUninit pbPtr 8 ∗ ptsToU64 (pbPtr + 8#64) .full w08 ∗
      (ptsToU64 (pbPtr + 0x10#64) .full w10 ∗ (ptsToU64 (pbPtr + 0x18#64) .full w18 ∗
        (ptsToU64 (pbPtr + 0x20#64) .full w20 ∗ (ptsToU64 (pbPtr + 0x28#64) .full w28 ∗
          (ptsToU64 (pbPtr + 0x30#64) .full w30 ∗ (ptsToU64 (pbPtr + 0x38#64) .full w38 ∗
            (ptsToU64 (pbPtr + 0x40#64) .full w40 ∗ (ptsToU64 (pbPtr + 0x48#64) .full w48 ∗
              (ptsToU64 (pbPtr + 0x50#64) .full w50 ∗ (ptsToU64 (pbPtr + 0x58#64) .full w58 ∗
                (ptsToU64 (pbPtr + 0x60#64) .full w60 ∗ (ptsToU64 (pbPtr + 0x68#64) .full w68 ∗
                  (ptsToU64 (pbPtr + 0x70#64) .full w70 ∗
                    (ptsToU64 (pbPtr + 0x78#64) .full w78 ∗ ptsToUninit (pbPtr + 0x80#64) 96))))))))))))))) ⊢
      |==> ptsToUninit pbPtr 0xe0 :=
    Entails.trans (sepConj_mono_right _ j) (Entails.trans (bupd_frame_l _ _)
      (bupd_mono (Entails.of_eq (ptsToUninit_add (m := 8) (n := 0xd8) (by decide)).symm)))
  exact reaches_bupd_in hall hperm hk

@[expose] def RecvEkDropOwn (m : MallocngIface onExit pl)
    (opt : Option PolynomialDecoder) (wCap wPtr wLen : BitVec 64) : SepProp :=
  match opt with
  | none => ⌜wCap = vecNoneNicheWord⌝
  | some d =>
    ∃ₛ cap : Nat,
      let vecs := (pbToProtoPolyDecoder d).pts
      ⌜wCap = BitVec.ofNat 64 cap ∧ wLen = BitVec.ofNat 64 vecs.length ∧
        vecs.length ≤ cap ∧ cap * 24 < 2 ^ 63 ∧
        wPtr ≠ 0#64 ∧ wPtr.toNat % 8 = 0 ∧ wPtr.toNat + cap * 24 ≤ 2 ^ 64⌝ ∗
      if cap = 0 then emp
      else SpqrByteVecSliceOwn m.Block wPtr .full vecs ∗
        ptsToUninit (wPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
        m.Block wPtr (cap * 24)

/-! ## 2. Pre-Clone Error Drops (`0x280c`, `0x2808`, `0x11f0`, `0x12a4`, `0x1244`, `0x05cc`) -/

private theorem ite_zero_emp {n : Nat} {P : SepProp} (h : n = 0) : (if n = 0 then emp else P) = emp := by
  subst h; rfl

theorem arm6_drop_280c (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr w58 w60 w68 wf8 : BitVec 64)
    (opt : Option PolynomialDecoder) (pb : V1State) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = w60) (hx23 : rb.x23 = w68)
    (hx25 : rb.x25.truncate 8 = 0#8) (hx27 : rb.x27 = w58) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x280c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xf8 ∗ ptsToU64 (sp0 + 0xf8#64) .full wf8 ∗
        ptsToUninit (sp0 + 0x100#64) 0x810 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗ RecvEkDropOwn m opt w58 w60 w68 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only
  have hwit := spqrErrWitness_of_tag_stateDecode rb.x25 wf8 rb.x28 hx25
  rcases opt with _ | d
  · dsimp only [RecvEkDropOwn]
    refine Reaches.mono_pre (show _ ⊢ ⌜w58 = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun hw58 => ?_)
    subst hw58
    exact jump_join (exec_drop_nested_280c_none m rb0 rb pbPtr sretPtr wf8 pb .stateDecode
      physAvail slotsAvail (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
      (statesSubStackNeed deps) physAvail slotsAvail hcode hb.hsp0 hb.hsp980 hb.hsret_bnd
      herr hcsF hsp hx19 hx27 (by omega) (by omega))
      (by sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [hwit]; sep_perm)
  · dsimp only [RecvEkDropOwn]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun cap => ?_
    set vecs := (pbToProtoPolyDecoder d).pts
    refine Reaches.mono_pre (show _ ⊢ ⌜w58 = BitVec.ofNat 64 cap ∧ w68 = BitVec.ofNat 64 vecs.length ∧
      vecs.length ≤ cap ∧ cap * 24 < 2 ^ 63 ∧ w60 ≠ 0#64 ∧ w60.toNat % 8 = 0 ∧
      w60.toNat + cap * 24 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨hw58, hw68, hle, hcap24, hne, hal, hbnd⟩ => ?_)
    subst hw58 hw68
    have hsub : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
    exact jump_join (exec_drop_nested_280c_some deps rb0 rb pbPtr sretPtr wf8 w60 cap vecs pb .stateDecode
      physAvail slotsAvail (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
      (statesSubStackNeed deps) physAvail slotsAvail hcode
      (hpl.ven_states_from_pb 0x283c (by decide)) (hpl.ven_states_from_pb 0x2858 (by decide))
      hb.hsp0 hb.hsp980 hb.hsret_bnd hsub herr hle hcap24 hne hal hbnd
      hcsF hsp hx19 hx20 hx23 hx27 (by omega) (by omega))
      (by sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [hwit]; sep_perm)

theorem arm6_drop_2808 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr w58 w60 w68 wf8 : BitVec 64)
    (opt : Option PolynomialDecoder) (pb : V1State) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = w60) (hx23 : rb.x23 = w68)
    (hx25 : rb.x25 = 0#64) (hx27 : rb.x27 = w58) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2808#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xf8 ∗ ptsToU64 (sp0 + 0xf8#64) .full wf8 ∗
        ptsToUninit (sp0 + 0x100#64) 0x810 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗ RecvEkDropOwn m opt w58 w60 w68 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only
  have hrb : rb =
      { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := w60, x23 := w68, x25 := 0#64, x27 := w58 } := by
    cases rb; subst hsp hx19 hx20 hx23 hx25 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x280c
  have htr0 : BitVec.truncate 8 (if (BitfieldOp.BFM == BitfieldOp.UBFM) = true then rb.x24 <<< 8
      else 0#64 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8) |||
        (rb.x24 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)) <<< 8) = 0#8 := by
    have hfalse : (BitfieldOp.BFM == BitfieldOp.UBFM) = false := rfl
    rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
    ext i hi; simp
  exact jump_join (arm6_drop_280c deps rb0 _ pbPtr sretPtr w58 w60 w68 wf8 opt pb physAvail slotsAvail
    hpl hcode hb herr (csStatesFrame_step hcsF _) rfl rfl rfl rfl htr0 rfl) (by sep_perm)

theorem arm6_err_11f0 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr w58 w60 w68 : BitVec 64)
    (opt : Option PolynomialDecoder) (pb : V1State) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = w60) (hx23 : rb.x23 = w68) (hx27 : rb.x27 = w58) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x11f0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x910 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗ RecvEkDropOwn m opt w58 w60 w68 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  rw [ptsToUninit_add (addr := sp0) (m := 0xf8) (n := 0x818) (by decide),
    ptsToUninit_add (addr := sp0 + 0xf8#64) (m := 8) (n := 0x810) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine materialize_u64_in (sp0 + 0xf8#64) (by sep_frame; exact Entails.rfl) fun wf8 => ?_
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x20 := w60, x23 := w68, x27 := w58 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx20 hx23 hx27 ⊢; subst hsp hx19 hx20 hx23 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x280c
  exact jump_join (arm6_drop_280c deps rb0 _ pbPtr sretPtr w58 w60 w68 wf8 opt pb physAvail slotsAvail
    hpl hcode hb herr (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl) (by dsimp only [sp0]; sep_perm)

private theorem arm6_free_hdr_256c (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr w58 w60 w68 : BitVec 64)
    (opt : Option PolynomialDecoder) (pb : V1State) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = w60) (hx23 : rb.x23 = w68)
    (hx25 : rb.x25 = 0#64) (hx27 : rb.x27 = w58) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x256c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xf8 ∗ ptsToU64 (sp0 + 0xf8#64) .full vecNoneNicheWord ∗
        ptsToUninit (sp0 + 0x100#64) 0x810 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗ RecvEkDropOwn m opt w58 w60 w68 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have hf8_bnd : (sp0 + 0xf8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hrb : rb =
      { rb with sp := sp0, x19 := sretPtr, x20 := w60, x23 := w68, x25 := 0#64, x27 := w58 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx20 hx23 hx25 hx27 ⊢
    subst hsp hx19 hx20 hx23 hx25 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x2578; sym_branch hbr_eq
  exact jump_join (arm6_drop_2808 deps rb0 _ pbPtr sretPtr w58 w60 w68 vecNoneNicheWord opt pb physAvail slotsAvail
    hpl hcode hb herr (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl) (by dsimp only [sp0]; sep_perm)

theorem arm6_err_12a4 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr w58 w60 w68 : BitVec 64)
    (hdr : List (BitVec 8)) (capHdr : Nat) (opt : Option PolynomialDecoder)
    (pb : V1State) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hhdr_le : hdr.length ≤ capHdr) (hchdr63 : capHdr < 2 ^ 63)
    (hphdr_ne : ptrHdr ≠ 0#64) (hphdr_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = ptrHdr) (hx1 : rb.x1 = BitVec.ofNat 64 capHdr)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = w60) (hx23 : rb.x23 = w68) (hx27 : rb.x27 = w58) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x12a4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x910 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capHdr = 0 then emp else ptsTo ptrHdr .full hdr ∗
          ptsToUninit (ptrHdr + BitVec.ofNat 64 hdr.length) (capHdr - hdr.length) ∗ m.Block ptrHdr capHdr) ∗
        RecvEkDropOwn m opt w58 w60 w68 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hv := hpl.ven_states_from_pb 0x2568 (by decide)
  refine reaches_bupd_in (reclaim_ite_buf m ptrHdr hdr capHdr hhdr_le (by omega))
    (by sep_frame; exact Entails.rfl) ?_
  have hrb : rb =
      { rb with
        sp := sp0, x0 := ptrHdr, x1 := BitVec.ofNat 64 capHdr, x19 := sretPtr,
        x20 := w60, x23 := w68, x27 := w58 } := by
    cases rb; dsimp only [sp0] at hsp hx0 hx1 hx19 hx20 hx23 hx27 ⊢
    subst hsp hx0 hx1 hx19 hx20 hx23 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x12a8; sym_branch hbr_hdr
  · rw [ite_zero_emp (cbz_zero_of_lt hchdr63 hbr_hdr), emp_sepConj,
      ptsToUninit_add (addr := sp0) (m := 0xf8) (n := 0x818) (by decide),
      ptsToUninit_add (addr := sp0 + 0xf8#64) (m := 8) (n := 0x810) (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine materialize_u64_in (sp0 + 0xf8#64) (by sep_frame; exact Entails.rfl) fun wf8 => ?_
    sym_steps to 0x2808
    exact jump_join (arm6_drop_2808 deps rb0 _ pbPtr sretPtr w58 w60 w68 wf8 opt pb physAvail slotsAvail
      hpl hcode hb herr (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl) (by dsimp only [sp0]; sep_perm)
  · simp only [cbz_ne_zero hbr_hdr, ↓reduceIte]
    have h98_bnd : (sp0 + 0x98#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
    have he0_bnd : (sp0 + 0xe0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
    have hf8_bnd : (sp0 + 0xf8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
    have sp_at (o m1 n1 : Nat) (h : m1 + n1 ≤ 2 ^ 64 := by decide) :
        ptsToUninit (sp0 + BitVec.ofNat 64 o) (m1 + n1) =
          (ptsToUninit (sp0 + BitVec.ofNat 64 o) m1 ∗ ptsToUninit (sp0 + BitVec.ofNat 64 (o + m1)) n1) := by
      rw [ptsToUninit_add h, BitVec.add_assoc, BitVec.ofNat_add]
    rw [ptsToUninit_add (addr := sp0) (m := 0x98) (n := 0x878) (by decide),
      sp_at 0x98 8 0x870, sp_at 0xa0 0x40 0x830, sp_at 0xe0 8 0x828,
      sp_at 0xe8 0x10 0x818, sp_at 0xf8 8 0x810]
    simp only [Nat.reduceAdd]
    sym_steps to 0x2568
    sym_call (dealloc_no_refund_ok deps ptrHdr capHdr physAvail slotsAvail)
    have hcs1 := csStatesFrame_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    refine reaches_bupd_in (forget_u64 (sp0 + 0x98#64) ptrHdr) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 (sp0 + 0xe0#64) (BitVec.ofNat 64 capHdr)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0x98 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0xa0 0x40 (by decide) (by simp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0xe0 8 (by decide) (by simp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in sp0 0xe8 0x10 (by decide) (by simp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm6_free_hdr_256c deps rb0 _ pbPtr sretPtr w58 w60 w68 opt pb physAvail slotsAvail
      hpl hcode hb herr hcs1 rfl rfl rfl rfl rfl rfl)
      (by simp only [Nat.reduceAdd, sp0]; sep_perm)

private theorem arm6_err_1278 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr ptrMk w58 w60 w68 : BitVec 64)
    (hdr : List (BitVec 8)) (a : ProtoAuthenticator) (capHdr capMk : Nat)
    (opt : Option PolynomialDecoder) (pb : V1State) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hhdr_le : hdr.length ≤ capHdr) (hchdr63 : capHdr < 2 ^ 63)
    (hphdr_ne : ptrHdr ≠ 0#64) (hphdr_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (hmk_le : a.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = ptrHdr) (hx1 : rb.x1 = BitVec.ofNat 64 capHdr)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = w60)
    (hx21 : rb.x21 = BitVec.ofNat 64 capMk) (hx22 : rb.x22 = ptrMk)
    (hx23 : rb.x23 = w68) (hx27 : rb.x27 = w58) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1278#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x910 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capHdr = 0 then emp else ptsTo ptrHdr .full hdr ∗
          ptsToUninit (ptrHdr + BitVec.ofNat 64 hdr.length) (capHdr - hdr.length) ∗ m.Block ptrHdr capHdr) ∗
        (if capMk = 0 then emp else ptsTo ptrMk .full a.macKey ∗
          ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk) ∗
        RecvEkDropOwn m opt w58 w60 w68 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hsp0_16 := hb.sp0_align16
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hv := hpl.ven_states_from_pb 0x1294 (by decide)
  refine reaches_bupd_in (reclaim_ite_buf m ptrMk a.macKey capMk hmk_le (by omega))
    (by sep_frame; exact Entails.rfl) ?_
  have hrb : rb =
      { rb with
        sp := sp0, x0 := ptrHdr, x1 := BitVec.ofNat 64 capHdr, x19 := sretPtr,
        x20 := w60, x21 := BitVec.ofNat 64 capMk, x22 := ptrMk, x23 := w68, x27 := w58 } := by
    cases rb; dsimp only [sp0] at hsp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx27 ⊢
    subst hsp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1278; sym_branch hbr_mk
  · rw [ite_zero_emp (cbz_zero_of_lt hcmk63 hbr_mk), emp_sepConj]
    exact jump_join (arm6_err_12a4 deps rb0 _ pbPtr sretPtr ptrHdr w58 w60 w68 hdr capHdr opt pb
      physAvail slotsAvail hpl hcode hb herr hhdr_le hchdr63 hphdr_ne hphdr_bnd
      (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl) (by dsimp only [sp0]; sep_perm)
  · simp only [cbz_ne_zero hbr_mk, ↓reduceIte]; sym_steps to 0x1294
    sym_call (dealloc_no_refund_ok deps ptrMk capMk physAvail slotsAvail)
    have hcs1 := csStatesFrame_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    sym_steps to 0x12a4
    exact jump_join (arm6_err_12a4 deps rb0 _ pbPtr sretPtr ptrHdr w58 w60 w68 hdr capHdr opt pb
      physAvail slotsAvail hpl hcode hb herr hhdr_le hchdr63 hphdr_ne hphdr_bnd
      (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl rfl rfl) (by dsimp only [sp0]; sep_perm)

theorem arm6_err_1244_auth (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr ptrRk ptrMk w58 w60 w68 : BitVec 64)
    (hdr : List (BitVec 8)) (a : ProtoAuthenticator) (capHdr capRk capMk : Nat)
    (opt : Option PolynomialDecoder) (pb : V1State) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hhdr_le : hdr.length ≤ capHdr) (hchdr63 : capHdr < 2 ^ 63)
    (hphdr_ne : ptrHdr ≠ 0#64) (hphdr_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (hrk_le : a.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63)
    (hprk_ne : ptrRk ≠ 0#64) (hprk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64)
    (hmk_le : a.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = ptrHdr) (hx1 : rb.x1 = BitVec.ofNat 64 capHdr)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = w60)
    (hx21 : rb.x21 = BitVec.ofNat 64 capMk) (hx22 : rb.x22 = ptrMk)
    (hx23 : rb.x23 = w68) (hx24 : rb.x24 = BitVec.ofNat 64 capRk)
    (hx26 : rb.x26 = ptrRk) (hx27 : rb.x27 = w58) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1244#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x910 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capHdr = 0 then emp else ptsTo ptrHdr .full hdr ∗
          ptsToUninit (ptrHdr + BitVec.ofNat 64 hdr.length) (capHdr - hdr.length) ∗ m.Block ptrHdr capHdr) ∗
        (if capRk = 0 then emp else ptsTo ptrRk .full a.rootKey ∗
          ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block ptrRk capRk) ∗
        (if capMk = 0 then emp else ptsTo ptrMk .full a.macKey ∗
          ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk) ∗
        RecvEkDropOwn m opt w58 w60 w68 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hsp0_16 := hb.sp0_align16
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hv := hpl.ven_states_from_pb 0x1268 (by decide)
  refine reaches_bupd_in (reclaim_ite_buf m ptrRk a.rootKey capRk hrk_le (by omega))
    (by sep_frame; exact Entails.rfl) ?_
  have hrb : rb =
      { rb with
        sp := sp0, x0 := ptrHdr, x1 := BitVec.ofNat 64 capHdr, x19 := sretPtr,
        x20 := w60, x21 := BitVec.ofNat 64 capMk, x22 := ptrMk, x23 := w68,
        x24 := BitVec.ofNat 64 capRk, x26 := ptrRk, x27 := w58 } := by
    cases rb; dsimp only [sp0] at hsp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx26 hx27 ⊢
    subst hsp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx26 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1248; sym_branch hbr_n1
  · exact False.elim (ofNat64_ne_nicheMinus1 hcrk63 ((cmn_minus1_beq_iff _).mp hbr_n1))
  · sym_branch hbr_rk
    · rw [ite_zero_emp (cbz_zero_of_lt hcrk63 hbr_rk), emp_sepConj]
      exact jump_join (arm6_err_1278 deps rb0 _ pbPtr sretPtr ptrHdr ptrMk w58 w60 w68 hdr a capHdr capMk opt pb
        physAvail slotsAvail hpl hcode hb herr hhdr_le hchdr63 hphdr_ne hphdr_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl) (by dsimp only [sp0]; sep_perm)
    · simp only [cbz_ne_zero hbr_rk, ↓reduceIte]; sym_steps to 0x1268
      sym_call (dealloc_no_refund_ok deps ptrRk capRk physAvail slotsAvail)
      have hcs1 := csStatesFrame_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
      sym_steps to 0x1278
      exact jump_join (arm6_err_1278 deps rb0 _ pbPtr sretPtr ptrHdr ptrMk w58 w60 w68 hdr a capHdr capMk opt pb
        physAvail slotsAvail hpl hcode hb herr hhdr_le hchdr63 hphdr_ne hphdr_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
        (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl) (by dsimp only [sp0]; sep_perm)

theorem arm6_err_1078 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr bufPts : BitVec 64)
    (capPts : Nat) (vecs : List (List (BitVec 8))) (pb : V1State) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode))
    (hle : vecs.length ≤ capPts) (hcap24 : capPts * 24 < 2 ^ 63)
    (hbuf_ne : bufPts ≠ 0#64) (hbuf_al : bufPts.toNat % 8 = 0) (hbuf_bnd : bufPts.toNat + capPts * 24 ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = bufPts)
    (hx23 : rb.x23 = BitVec.ofNat 64 vecs.length) (hx27 : rb.x27 = BitVec.ofNat 64 capPts) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1078#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x910 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capPts = 0 then emp else SpqrByteVecSliceOwn m.Block bufPts .full vecs ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 (vecs.length * 24)) ((capPts - vecs.length) * 24) ∗
          m.Block bufPts (capPts * 24)) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hsub : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  rw [ptsToUninit_add (addr := sp0) (m := 0xf8) (n := 0x818) (by decide),
    ptsToUninit_add (addr := sp0 + 0xf8#64) (m := 8) (n := 0x810) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine materialize_u64_in (sp0 + 0xf8#64) (by sep_frame; exact Entails.rfl) fun wf8 => ?_
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x20 := bufPts,
        x23 := BitVec.ofNat 64 vecs.length, x27 := BitVec.ofNat 64 capPts } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx20 hx23 hx27 ⊢; subst hsp hx19 hx20 hx23 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x2814
  have hwit := spqrErrWitness_msgDecode wf8 rb.x28
  exact jump_join (exec_drop_nested_2814 deps rb0 _ pbPtr sretPtr wf8 bufPts capPts vecs pb .msgDecode
    physAvail slotsAvail (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
    (statesSubStackNeed deps) physAvail slotsAvail hcode
    (hpl.ven_states_from_pb 0x283c (by decide)) (hpl.ven_states_from_pb 0x2858 (by decide))
    hb.hsp0 hb.hsp980 hb.hsret_bnd hsub herr hle hcap24 hbuf_ne hbuf_al hbuf_bnd
    (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl (by omega) (by omega))
    (by sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [hwit]; dsimp only [sp0]; sep_perm)

theorem arm6_free_hdr_0624 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr bufPts : BitVec 64)
    (hdr : List (BitVec 8)) (capHdr capPts : Nat) (vecs : List (List (BitVec 8)))
    (pb : V1State) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode))
    (hhdr_le : hdr.length ≤ capHdr) (hchdr63 : capHdr < 2 ^ 63)
    (hphdr_ne : ptrHdr ≠ 0#64) (hphdr_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (hle : vecs.length ≤ capPts) (hcap24 : capPts * 24 < 2 ^ 63)
    (hbuf_ne : bufPts ≠ 0#64) (hbuf_al : bufPts.toNat % 8 = 0) (hbuf_bnd : bufPts.toNat + capPts * 24 ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = ptrHdr) (hx1 : rb.x1 = BitVec.ofNat 64 capHdr)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = bufPts)
    (hx23 : rb.x23 = BitVec.ofNat 64 vecs.length) (hx27 : rb.x27 = BitVec.ofNat 64 capPts) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0624#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x910 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capHdr = 0 then emp else ptsTo ptrHdr .full hdr ∗
          ptsToUninit (ptrHdr + BitVec.ofNat 64 hdr.length) (capHdr - hdr.length) ∗ m.Block ptrHdr capHdr) ∗
        (if capPts = 0 then emp else SpqrByteVecSliceOwn m.Block bufPts .full vecs ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 (vecs.length * 24)) ((capPts - vecs.length) * 24) ∗
          m.Block bufPts (capPts * 24)) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hsp0_16 := hb.sp0_align16
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hv := hpl.ven_states_from_pb 0x062c (by decide)
  refine reaches_bupd_in (reclaim_ite_buf m ptrHdr hdr capHdr hhdr_le (by omega))
    (by sep_frame; exact Entails.rfl) ?_
  have hrb : rb =
      { rb with
        sp := sp0, x0 := ptrHdr, x1 := BitVec.ofNat 64 capHdr, x19 := sretPtr,
        x20 := bufPts, x23 := BitVec.ofNat 64 vecs.length, x27 := BitVec.ofNat 64 capPts } := by
    cases rb; dsimp only [sp0] at hsp hx0 hx1 hx19 hx20 hx23 hx27 ⊢
    subst hsp hx0 hx1 hx19 hx20 hx23 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x0624; sym_branch hbr_hdr
  · rw [ite_zero_emp (cbz_zero_of_lt hchdr63 hbr_hdr), emp_sepConj]
    exact jump_join (arm6_err_1078 deps rb0 _ pbPtr sretPtr bufPts capPts vecs pb physAvail slotsAvail
      hpl hcode hb herr hle hcap24 hbuf_ne hbuf_al hbuf_bnd
      (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl) (by dsimp only [sp0]; sep_perm)
  · simp only [cbz_ne_zero hbr_hdr, ↓reduceIte]; sym_steps to 0x062c
    sym_call (dealloc_no_refund_ok deps ptrHdr capHdr physAvail slotsAvail)
    have hcs1 := csStatesFrame_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    rw [ptsToUninit_add (addr := sp0) (m := 0xf8) (n := 0x818) (by decide),
      ptsToUninit_add (addr := sp0 + 0xf8#64) (m := 8) (n := 0x810) (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine materialize_u64_in (sp0 + 0xf8#64) (by sep_frame; exact Entails.rfl) fun wf8 => ?_
    sym_steps to 0x2814
    exact jump_join (exec_drop_nested_2814 deps rb0 _ pbPtr sretPtr wf8 bufPts capPts vecs pb .msgDecode
      physAvail slotsAvail (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
      (statesSubStackNeed deps) physAvail slotsAvail hcode
      (hpl.ven_states_from_pb 0x283c (by decide)) (hpl.ven_states_from_pb 0x2858 (by decide))
      hb.hsp0 hb.hsp980 hb.hsret_bnd hsn herr hle hcap24 hbuf_ne hbuf_al hbuf_bnd
      (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl (by omega) (by omega))
      (by sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [spqrErrWitness_msgDecode wf8 rb.x28]; dsimp only [sp0]; sep_cancel)

private theorem arm6_free_mk_0600 (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr ptrMk bufPts : BitVec 64)
    (hdr : List (BitVec 8)) (a : ProtoAuthenticator) (capHdr capMk capPts : Nat)
    (vecs : List (List (BitVec 8))) (pb : V1State) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode))
    (hhdr_le : hdr.length ≤ capHdr) (hchdr63 : capHdr < 2 ^ 63)
    (hphdr_ne : ptrHdr ≠ 0#64) (hphdr_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (hmk_le : a.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hle : vecs.length ≤ capPts) (hcap24 : capPts * 24 < 2 ^ 63)
    (hbuf_ne : bufPts ≠ 0#64) (hbuf_al : bufPts.toNat % 8 = 0) (hbuf_bnd : bufPts.toNat + capPts * 24 ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = ptrHdr) (hx1 : rb.x1 = BitVec.ofNat 64 capHdr)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = bufPts)
    (hx21 : rb.x21 = BitVec.ofNat 64 capMk) (hx22 : rb.x22 = ptrMk)
    (hx23 : rb.x23 = BitVec.ofNat 64 vecs.length) (hx27 : rb.x27 = BitVec.ofNat 64 capPts) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0600#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x910 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capHdr = 0 then emp else ptsTo ptrHdr .full hdr ∗
          ptsToUninit (ptrHdr + BitVec.ofNat 64 hdr.length) (capHdr - hdr.length) ∗ m.Block ptrHdr capHdr) ∗
        (if capMk = 0 then emp else ptsTo ptrMk .full a.macKey ∗
          ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk) ∗
        (if capPts = 0 then emp else SpqrByteVecSliceOwn m.Block bufPts .full vecs ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 (vecs.length * 24)) ((capPts - vecs.length) * 24) ∗
          m.Block bufPts (capPts * 24)) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hsp0_16 := hb.sp0_align16
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hv := hpl.ven_states_from_pb 0x0618 (by decide)
  refine reaches_bupd_in (reclaim_ite_buf m ptrMk a.macKey capMk hmk_le (by omega))
    (by sep_frame; exact Entails.rfl) ?_
  have hrb : rb =
      { rb with
        sp := sp0, x0 := ptrHdr, x1 := BitVec.ofNat 64 capHdr, x19 := sretPtr,
        x20 := bufPts, x21 := BitVec.ofNat 64 capMk, x22 := ptrMk,
        x23 := BitVec.ofNat 64 vecs.length, x27 := BitVec.ofNat 64 capPts } := by
    cases rb; dsimp only [sp0] at hsp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx27 ⊢
    subst hsp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x0600; sym_branch hbr_mk
  · rw [ite_zero_emp (cbz_zero_of_lt hcmk63 hbr_mk), emp_sepConj]
    exact jump_join (arm6_free_hdr_0624 deps rb0 _ pbPtr sretPtr ptrHdr bufPts hdr capHdr capPts vecs pb
      physAvail slotsAvail hpl hcode hb herr hhdr_le hchdr63 hphdr_ne hphdr_bnd hle hcap24 hbuf_ne hbuf_al hbuf_bnd
      (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl) (by dsimp only [sp0]; sep_perm)
  · simp only [cbz_ne_zero hbr_mk, ↓reduceIte]; sym_steps to 0x0618
    sym_call (dealloc_no_refund_ok deps ptrMk capMk physAvail slotsAvail)
    have hcs1 := csStatesFrame_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    sym_steps to 0x0624
    exact jump_join (arm6_free_hdr_0624 deps rb0 _ pbPtr sretPtr ptrHdr bufPts hdr capHdr capPts vecs pb
      physAvail slotsAvail hpl hcode hb herr hhdr_le hchdr63 hphdr_ne hphdr_bnd hle hcap24 hbuf_ne hbuf_al hbuf_bnd
      (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl rfl rfl) (by dsimp only [sp0]; sep_perm)

theorem arm6_err_05cc_auth (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ptrHdr ptrRk ptrMk bufPts : BitVec 64)
    (hdr : List (BitVec 8)) (a : ProtoAuthenticator) (capHdr capRk capMk capPts : Nat)
    (vecs : List (List (BitVec 8))) (pb : V1State) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode))
    (hhdr_le : hdr.length ≤ capHdr) (hchdr63 : capHdr < 2 ^ 63)
    (hphdr_ne : ptrHdr ≠ 0#64) (hphdr_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (hrk_le : a.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63)
    (hprk_ne : ptrRk ≠ 0#64) (hprk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64)
    (hmk_le : a.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hle : vecs.length ≤ capPts) (hcap24 : capPts * 24 < 2 ^ 63)
    (hbuf_ne : bufPts ≠ 0#64) (hbuf_al : bufPts.toNat % 8 = 0) (hbuf_bnd : bufPts.toNat + capPts * 24 ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx0 : rb.x0 = ptrHdr) (hx1 : rb.x1 = BitVec.ofNat 64 capHdr)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = bufPts)
    (hx21 : rb.x21 = BitVec.ofNat 64 capMk) (hx22 : rb.x22 = ptrMk)
    (hx23 : rb.x23 = BitVec.ofNat 64 vecs.length) (hx24 : rb.x24 = BitVec.ofNat 64 capRk)
    (hx26 : rb.x26 = ptrRk) (hx27 : rb.x27 = BitVec.ofNat 64 capPts) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x05cc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x910 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        (if capHdr = 0 then emp else ptsTo ptrHdr .full hdr ∗
          ptsToUninit (ptrHdr + BitVec.ofNat 64 hdr.length) (capHdr - hdr.length) ∗ m.Block ptrHdr capHdr) ∗
        (if capRk = 0 then emp else ptsTo ptrRk .full a.rootKey ∗
          ptsToUninit (ptrRk + BitVec.ofNat 64 a.rootKey.length) (capRk - a.rootKey.length) ∗ m.Block ptrRk capRk) ∗
        (if capMk = 0 then emp else ptsTo ptrMk .full a.macKey ∗
          ptsToUninit (ptrMk + BitVec.ofNat 64 a.macKey.length) (capMk - a.macKey.length) ∗ m.Block ptrMk capMk) ∗
        (if capPts = 0 then emp else SpqrByteVecSliceOwn m.Block bufPts .full vecs ∗
          ptsToUninit (bufPts + BitVec.ofNat 64 (vecs.length * 24)) ((capPts - vecs.length) * 24) ∗
          m.Block bufPts (capPts * 24)) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only; set sp0 := rb0.sp - 0x980#64
  have hsp0_16 := hb.sp0_align16
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hv := hpl.ven_states_from_pb 0x05f4 (by decide)
  refine reaches_bupd_in (reclaim_ite_buf m ptrRk a.rootKey capRk hrk_le (by omega))
    (by sep_frame; exact Entails.rfl) ?_
  have hrb : rb =
      { rb with
        sp := sp0, x0 := ptrHdr, x1 := BitVec.ofNat 64 capHdr, x19 := sretPtr,
        x20 := bufPts, x21 := BitVec.ofNat 64 capMk, x22 := ptrMk,
        x23 := BitVec.ofNat 64 vecs.length, x24 := BitVec.ofNat 64 capRk,
        x26 := ptrRk, x27 := BitVec.ofNat 64 capPts } := by
    cases rb; dsimp only [sp0] at hsp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx26 hx27 ⊢
    subst hsp hx0 hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx26 hx27; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x05d0; sym_branch hbr_uc
  · exact False.elim (ofNat64_ne_nicheMinus1 hchdr63 ((cmn_minus1_beq_iff _).mp hbr_uc))
  · sym_steps to 0x05d8; sym_branch hbr_au
    · exact False.elim (ofNat64_ne_nicheMinus1 hcrk63 ((cmn_minus1_beq_iff _).mp hbr_au))
    · sym_branch hbr_rk
      · rw [ite_zero_emp (cbz_zero_of_lt hcrk63 hbr_rk), emp_sepConj]
        exact jump_join (arm6_free_mk_0600 deps rb0 _ pbPtr sretPtr ptrHdr ptrMk bufPts hdr a capHdr capMk capPts vecs pb
          physAvail slotsAvail hpl hcode hb herr hhdr_le hchdr63 hphdr_ne hphdr_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
          hle hcap24 hbuf_ne hbuf_al hbuf_bnd (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl rfl rfl rfl)
          (by dsimp only [sp0]; sep_perm)
      · simp only [cbz_ne_zero hbr_rk, ↓reduceIte]; sym_steps to 0x05f4
        sym_call (dealloc_no_refund_ok deps ptrRk capRk physAvail slotsAvail)
        have hcs1 := csStatesFrame_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
        sym_steps to 0x0600
        exact jump_join (arm6_free_mk_0600 deps rb0 _ pbPtr sretPtr ptrHdr ptrMk bufPts hdr a capHdr capMk capPts vecs pb
          physAvail slotsAvail hpl hcode hb herr hhdr_le hchdr63 hphdr_ne hphdr_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
          hle hcap24 hbuf_ne hbuf_al hbuf_bnd (csStatesFrame_step hcs1 _) rfl rfl rfl rfl rfl rfl rfl rfl rfl)
          (by dsimp only [sp0]; sep_perm)

end Arm6b

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm6b
