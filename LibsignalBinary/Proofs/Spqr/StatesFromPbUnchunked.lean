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
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import VerifiedLibraries.RustStd
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `unchunked::EkSentCt1Received::from_pb` (`StatesFromPbUnchunked`)

Defines `ekSentCt1RecvFromPbSpec` and proves `0-sorry` `ek_sent_ct1_received_from_pb_atom_ok`
(`EkSentCt1Received::from_pb`, `89` insns, `0x68` B) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_emp emp_sepConj
  sepExists_intro sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left
  ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator ProtoAuthenticator V1State
  CIPHERTEXT1_SIZE DECAPSULATION_KEY_SIZE
  spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSentCt1Received)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn ProtoAuthenticatorOwn
  reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn UnchunkedEkSentCt1ReceivedPBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedEkSentCt1ReceivedOwn EkSentCt1ReceivedResultOwn
  authFromPbCallSpec_frameX16 authFromPbCallSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  ekSentCt1RecvFromPbAtom authFromPbAtom
  SpqrStatesFromPbPlacement SpqrStatesFromPbDeps
  OptAuthMaxOk auth_keys_le_max_of_phys
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_ok forget_vec_hdr24 pack_stateDecode_err
  ofNat64_ne_nicheMinus1 add_ofNat_bound
  DropVecSlot spqrByteVecOwn_to_dropVecSlot
  dqHalf split_byteVec_half rejoin_byteVec_half_reclaim
  pack_byteVec_hdr pack_dropVecSlot_raw
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  CsAboveX22 regs_with_sp_x19 regs_with_sp_x19_x0 csAboveX22_step csAboveX22_after_call jump_join
  cbz_zero_of_lt cbz_ne_zero cbnz_ne_zero cbnz_zero_of_lt
  cmp_bne_ne cmp_bne_eq_of_lt cmn_minus1_beq_iff
  reaches_bupd_in reaches_rw_in reaches_merge_uninit_in
  open_dropVecSlot_in open_byteVec_in materialize_err_in
  open_optProtoAuth_none_in open_protoAuth_in open_auth_in open_authCall_post_in
  forget_optProtoAuth_none forget_u64 forget_merge_u64_in
  split_ptsTo128 split_ptsTo256 merge_4u64
  pack_auth_hdrs reclaim_ite_buf
)

attribute [local simp]
  authFromPbCallSpec_frameX16 authFromPbCallSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-! ## 1. `EkSentCt1Received::from_pb` `AbiSpec` & Cost Helpers -/

@[expose] def ekSentCt1RecvFromPbPhysNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (pb : V1State.Unchunked.EkSentCt1Received) : Nat :=
  match pb.auth with | none => 0 | some a => deps.authPhysNeed a

@[expose] def ekSentCt1RecvFromPbSlotsNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (pb : V1State.Unchunked.EkSentCt1Received) : Nat :=
  match pb.auth with | none => 0 | some a => deps.authSlotsNeed a

@[expose] def ekSentCt1RecvFromPbStackNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Nat :=
  0x90 + Nat.max deps.authStackNeed deps.deallocSN

/-- Internal Rust ABI contract for `EkSentCt1Received::from_pb(outPtr @ x0, pbPtr @ x1)`. -/
@[expose] def ekSentCt1RecvFromPbSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : V1State.Unchunked.EkSentCt1Received)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = pbPtr ∧
      outPtr.toNat + 0x68 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x68 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x68 ∗
    UnchunkedEkSentCt1ReceivedPBOwn block pbPtr .full pb ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      EkSentCt1ReceivedResultOwn (F := F) block outPtr .full
        (EkSentCt1Received.from_pb (spqrAuthApi F) pb) ∗
      ptsToUninit pbPtr 0x68 ∗
      heap physAfter slotsAfter

@[simp]
theorem ekSentCt1RecvFromPbSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : V1State.Unchunked.EkSentCt1Received)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (ekSentCt1RecvFromPbSpec F heap block outPtr pbPtr pb
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem ekSentCt1RecvFromPbSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : V1State.Unchunked.EkSentCt1Received)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (ekSentCt1RecvFromPbSpec F heap block outPtr pbPtr pb
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem pack_ekSentCt1_err {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (bs23 tail : List (BitVec 8))
    (hbnd : outPtr.toNat + 0x68 ≤ 2 ^ 64) (h23 : bs23.length = 23) (htail : tail.length = 72) :
    (ptsToU64 outPtr .full vecNoneNicheWord ∗ ptsToU8 (outPtr + 8#64) .full 0#8 ∗
      ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail) ⊢
      EkSentCt1ReceivedResultOwn (F := F) block outPtr .full (.error (.err .stateDecode)) := by
  have herr_bnd : (outPtr + 8#64).toNat + 0x18 ≤ 2 ^ 64 := add_ofNat_bound hbnd (by decide)
  have h9 : (outPtr + 8#64) + 1#64 = outPtr + 9#64 := by rw [BitVec.add_assoc]; rfl
  have herr := pack_stateDecode_err (outPtr + 8#64) bs23 herr_bnd h23
  rw [h9] at herr; dsimp only [EkSentCt1ReceivedResultOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine pure_sepConj_intro_left ⟨hbnd, htail⟩ ?_
  sep_rw [herr]; sep_cancel

/-! ## 2. Deliverable 2: `EkSentCt1Received::from_pb` (`ek_sent_ct1_received_from_pb_atom_ok`) -/

set_option maxHeartbeats 400000 in
private theorem ekSentCt1_err_b0 {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb rb_b0 : MachineRegs) (outPtr pbPtr : BitVec 64)
    (pb : V1State.Unchunked.EkSentCt1Received) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvFromPbAtom pl)
    (hsp : rb.sp.toNat % 16 = 0) (hsp90 : 0x90 ≤ rb.sp.toNat)
    (hout_bnd : outPtr.toNat + 0x68 ≤ 2 ^ 64) (hpb_bnd : pbPtr.toNat + 0x68 ≤ 2 ^ 64)
    (herr_eq : EkSentCt1Received.from_pb (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcs_b0 : CsAboveX22 rb rb_b0)
    (hsp_b0 : rb_b0.sp = rb.sp - 0x90#64) (hx19_b0 : rb_b0.x19 = pbPtr) (hx0_b0 : rb_b0.x0 = outPtr) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvFromPbAtom.id + 0xb0#64)
      (ctx ∗ regsOwn rb_b0 ∗
        StackBelow (rb.sp - 0x90#64) (Nat.max deps.authStackNeed deps.deallocSN) ∗
        ptsToUninit (rb.sp - 0x90#64) 0x60 ∗
        ptsTo ((rb.sp - 0x90#64) + 0x60#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 0x90#64) + 0x70#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo ((rb.sp - 0x90#64) + 0x80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToUninit outPtr 0x68 ∗
        DropVecSlot m pbPtr ∗ DropVecSlot m (pbPtr + 0x18#64) ∗
        OptProtoAuthenticatorOwn m.Block (pbPtr + 0x30#64) .full pb.auth ∗
        ptsToUninit (pbPtr + 0x60#64) 8 ∗ m.Heap physAvail slotsAvail)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb.sp (0x90 + Nat.max deps.authStackNeed deps.deallocSN) ∗
          (∃ₛ physAfter slotsAfter : Nat,
            ⌜physAvail - ekSentCt1RecvFromPbPhysNeed deps pb ≤ physAfter ∧
              slotsAvail - ekSentCt1RecvFromPbSlotsNeed deps pb ≤ slotsAfter⌝ ∗
            EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full
              (EkSentCt1Received.from_pb (spqrAuthApi F) pb) ∗
            ptsToUninit pbPtr 0x68 ∗ m.Heap physAfter slotsAfter)) := by
  have _ := hpb_bnd
  have hsp_al : (rb.sp - 0x90#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp90)]
    change (rb.sp.toNat - 0x90) % 16 = 0; omega
  set postGoal : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
      StackBelow rb.sp (0x90 + Nat.max deps.authStackNeed deps.deallocSN) ∗
      (∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - ekSentCt1RecvFromPbPhysNeed deps pb ≤ physAfter ∧
          slotsAvail - ekSentCt1RecvFromPbSlotsNeed deps pb ≤ slotsAfter⌝ ∗
        EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full
          (EkSentCt1Received.from_pb (spqrAuthApi F) pb) ∗
        ptsToUninit pbPtr 0x68 ∗ m.Heap physAfter slotsAfter)
  have htail_ec : ∀ rb_ec : MachineRegs,
      CsAboveX22 rb rb_ec → rb_ec.sp = rb.sp - 0x90#64 → rb_ec.x19 = pbPtr →
      Reaches onExit (pl.atomAddr ekSentCt1RecvFromPbAtom.id + 0xec#64)
        (ctx ∗ regsOwn rb_ec ∗
          StackBelow (rb.sp - 0x90#64) (Nat.max deps.authStackNeed deps.deallocSN) ∗
          ptsToUninit (rb.sp - 0x90#64) 0x60 ∗
          ptsTo ((rb.sp - 0x90#64) + 0x60#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
          ptsTo ((rb.sp - 0x90#64) + 0x70#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
          ptsTo ((rb.sp - 0x90#64) + 0x80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
          EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full (.error (.err .stateDecode)) ∗
          DropVecSlot m pbPtr ∗ DropVecSlot m (pbPtr + 0x18#64) ∗
          ptsToUninit (pbPtr + 0x30#64) 0x38 ∗ m.Heap physAvail slotsAvail) postGoal := by
    intro rb_ec hcs_ec hsp_ec hx19_ec
    refine open_dropVecSlot_in m pbPtr (by sep_frame; exact Entails.rfl)
      fun capD bufD lenD hd24 hd63 _ _ => ?_
    refine open_dropVecSlot_in m (pbPtr + 0x18#64) (by sep_frame; exact Entails.rfl)
      fun capC bufC lenC hc24 hc63 _ _ => ?_
    have hc20 : (pbPtr + 0x18#64) + 8#64 = pbPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
    have hc28 : (pbPtr + 0x18#64) + 16#64 = pbPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
    suffices h100 : ∀ rb_100 : MachineRegs,
        CsAboveX22 rb rb_100 → rb_100.sp = rb.sp - 0x90#64 → rb_100.x19 = pbPtr →
        Reaches onExit (pl.atomAddr ekSentCt1RecvFromPbAtom.id + 0x100#64)
          (ctx ∗ regsOwn rb_100 ∗
            StackBelow (rb.sp - 0x90#64) (Nat.max deps.authStackNeed deps.deallocSN) ∗
            ptsToUninit pbPtr 0x18 ∗
            ptsToUninit (rb.sp - 0x90#64) 0x60 ∗
            ptsTo ((rb.sp - 0x90#64) + 0x60#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
            ptsTo ((rb.sp - 0x90#64) + 0x70#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
            ptsTo ((rb.sp - 0x90#64) + 0x80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
            EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full (.error (.err .stateDecode)) ∗
            ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capC) ∗
            ptsToU64 (pbPtr + 0x20#64) .full bufC ∗ ptsToU64 (pbPtr + 0x28#64) .full lenC ∗
            (if capC = 0 then emp else ptsToUninit bufC capC ∗ m.Block bufC capC) ∗
            ptsToUninit (pbPtr + 0x30#64) 0x38 ∗ m.Heap physAvail slotsAvail) postGoal by
      rw [hc20, hc28]
      conv in regsOwn _ => rw [regs_with_sp_x19 hsp_ec hx19_ec]
      sym_steps to 0xf0; sym_branch hcbzD
      · have hd0 := cbz_zero_of_lt hd63 hcbzD
        subst hd0; simp only [↓reduceIte, emp_sepConj]
        refine reaches_bupd_in (forget_vec_hdr24 pbPtr 0#64 bufD lenD hd24)
          (by sep_frame; exact Entails.rfl) ?_
        refine jump_join (h100 _ ?_ rfl rfl) (by sep_perm)
        exact csAboveX22_step hcs_ec _
      · have hd0 := cbz_ne_zero hcbzD
        simp only [hd0, ↓reduceIte]
        have _hvenfc := hpl.ven_ek_sent_ct1 0xfc (by decide)
        sym_steps to 0xfc
        have hdeallocD := dealloc_no_refund_ok deps bufD capD physAvail slotsAvail
        sym_call hdeallocD
        refine reaches_bupd_in (forget_vec_hdr24 pbPtr (BitVec.ofNat 64 capD) bufD lenD hd24)
          (by sep_frame; exact Entails.rfl) ?_
        refine jump_join (h100 _ ?_ rfl rfl) (by sep_perm)
        exact csAboveX22_after_call hcs_ec ‹_›
    intro rb_100 hcs_100 hsp_100 hx19_100
    unfold CsAboveX22 at hcs_100
    conv in regsOwn _ => rw [regs_with_sp_x19 hsp_100 hx19_100]
    sym_steps to 0x104; sym_branch hcbzC
    · have hc0 := cbz_zero_of_lt hc63 hcbzC
      subst hc0; simp only [↓reduceIte, emp_sepConj]; sym_steps to 0x160
      rw [← hc20, ← hc28]
      refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x18#64) 0#64 bufC lenC hc24)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in pbPtr 0x18 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in pbPtr 0x30 0x38 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_stack_free; dsimp only [postGoal]; rw [herr_eq]; sym_ret
      refine Entails.trans ?_ (Carbon.bupd_intro _)
      refine Entails.trans ?_ (sepExists_intro _ physAvail)
      refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_perm)
    · have hc0 := cbz_ne_zero hcbzC
      simp only [hc0, ↓reduceIte]
      have _hven124 := hpl.ven_ek_sent_ct1 0x124 (by decide)
      sym_steps to 0x124; rw [← hc20, ← hc28]
      refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x18#64) (BitVec.ofNat 64 capC) bufC lenC hc24)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in pbPtr 0x18 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in pbPtr 0x30 0x38 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_stack_free; dsimp only [postGoal]; rw [herr_eq, Nat.add_comm 0x90]
      have hdeallocC := dealloc_no_refund_ok deps bufC capC physAvail slotsAvail
      sym_call hdeallocC; sep_cancel
      refine Entails.trans ?_ (sepExists_intro _ physAvail)
      refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_perm)
  refine materialize_err_in outPtr 0x68 72 (by decide) rfl (by sep_frame; exact Entails.rfl)
    fun bs23 tail h23 htail => ?_
  conv in regsOwn _ => rw [regs_with_sp_x19_x0 hsp_b0 hx19_b0 hx0_b0]
  cases hauth : pb.auth with
  | none =>
    refine open_optProtoAuth_none_in m.Block (pbPtr + 0x30#64) (by sep_frame; exact Entails.rfl)
      fun authTail ha48 hatail => ?_
    sym_steps to 0xec
    refine reaches_rw_in (pack_ekSentCt1_err (F := F) m.Block outPtr bs23 tail hout_bnd h23 htail)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_optProtoAuth_none (pbPtr + 0x30#64) authTail ha48 hatail)
      (by sep_frame; exact Entails.rfl) ?_
    have h60 : (pbPtr + 0x30#64) + 0x30#64 = pbPtr + 0x60#64 := by rw [BitVec.add_assoc]; rfl
    rw [← h60]
    refine reaches_merge_uninit_in (pbPtr + 0x30#64) 0x30 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine jump_join (htail_ec _ ?_ rfl rfl) (by sep_perm)
    exact csAboveX22_step hcs_b0 _
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn]
    refine open_protoAuth_in m.Block (pbPtr + 0x30#64) a (by sep_frame; exact Entails.rfl) fun _ => ?_
    refine reaches_bupd_in (spqrByteVecOwn_to_dropVecSlot m (pbPtr + 0x30#64) a.rootKey)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (spqrByteVecOwn_to_dropVecSlot m ((pbPtr + 0x30#64) + 24#64) a.macKey)
      (by sep_frame; exact Entails.rfl) ?_
    refine open_dropVecSlot_in m (pbPtr + 0x30#64) (by sep_frame; exact Entails.rfl)
      fun capRk bufRk lenRk hr24 hr63 _ _ => ?_
    refine open_dropVecSlot_in m ((pbPtr + 0x30#64) + 24#64) (by sep_frame; exact Entails.rfl)
      fun capMk bufMk lenMk hm24 hm63 _ _ => ?_
    have h38 : (pbPtr + 0x30#64) + 8#64 = pbPtr + 0x38#64 := by rw [BitVec.add_assoc]; rfl
    have h40 : (pbPtr + 0x30#64) + 16#64 = pbPtr + 0x40#64 := by rw [BitVec.add_assoc]; rfl
    have h48 : (pbPtr + 0x30#64) + 24#64 = pbPtr + 0x48#64 := by rw [BitVec.add_assoc]; rfl
    have h50 : (pbPtr + 0x48#64) + 8#64 = pbPtr + 0x50#64 := by rw [BitVec.add_assoc]; rfl
    have h58 : (pbPtr + 0x48#64) + 16#64 = pbPtr + 0x58#64 := by rw [BitVec.add_assoc]; rfl
    rw [h48, h38, h40, h50, h58]; sym_steps to 0xc4; sym_branch hcmn
    · exfalso; exact ofNat64_ne_nicheMinus1 hr63 ((cmn_minus1_beq_iff _).mp hcmn)
    · suffices hd8 : ∀ rb_d8 : MachineRegs,
          CsAboveX22 rb rb_d8 → rb_d8.sp = rb.sp - 0x90#64 → rb_d8.x19 = pbPtr →
          Reaches onExit (pl.atomAddr ekSentCt1RecvFromPbAtom.id + 0xd8#64)
            (ctx ∗ regsOwn rb_d8 ∗
              StackBelow (rb.sp - 0x90#64) (Nat.max deps.authStackNeed deps.deallocSN) ∗
              ptsToUninit (rb.sp - 0x90#64) 0x60 ∗
              ptsTo ((rb.sp - 0x90#64) + 0x60#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
              ptsTo ((rb.sp - 0x90#64) + 0x70#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
              ptsTo ((rb.sp - 0x90#64) + 0x80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
              EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full (.error (.err .stateDecode)) ∗
              ptsToUninit (pbPtr + 0x30#64) 0x18 ∗
              ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 capMk) ∗
              ptsToU64 (pbPtr + 0x50#64) .full bufMk ∗ ptsToU64 (pbPtr + 0x58#64) .full lenMk ∗
              (if capMk = 0 then emp else ptsToUninit bufMk capMk ∗ m.Block bufMk capMk) ∗
              DropVecSlot m pbPtr ∗ DropVecSlot m (pbPtr + 0x18#64) ∗
              ptsToUninit (pbPtr + 0x60#64) 8 ∗ m.Heap physAvail slotsAvail) postGoal by
        sym_branch hcbzR
        · have hr0 := cbz_zero_of_lt hr63 hcbzR
          subst hr0; simp only [↓reduceIte, emp_sepConj]; rw [← h38, ← h40]
          refine reaches_rw_in (pack_ekSentCt1_err (F := F) m.Block outPtr bs23 tail hout_bnd h23 htail)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x30#64) 0#64 bufRk lenRk hr24)
            (by sep_frame; exact Entails.rfl) ?_
          refine jump_join (hd8 _ ?_ rfl rfl) (by sep_perm)
          exact csAboveX22_step hcs_b0 _
        · have hr0 := cbz_ne_zero hcbzR
          simp only [hr0, ↓reduceIte]
          have _hvend4 := hpl.ven_ek_sent_ct1 0xd4 (by decide)
          sym_steps to 0xd4; have hdeallocR := dealloc_no_refund_ok deps bufRk capRk physAvail slotsAvail
          sym_call hdeallocR; rw [← h38, ← h40]
          refine reaches_rw_in (pack_ekSentCt1_err (F := F) m.Block outPtr bs23 tail hout_bnd h23 htail)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x30#64) (BitVec.ofNat 64 capRk) bufRk lenRk hr24)
            (by sep_frame; exact Entails.rfl) ?_
          refine jump_join (hd8 _ ?_ rfl rfl) (by sep_perm)
          exact csAboveX22_after_call hcs_b0 ‹_›
      intro rb_d8 hcs_d8 hsp_d8 hx19_d8
      conv in regsOwn _ => rw [regs_with_sp_x19 hsp_d8 hx19_d8]
      sym_steps to 0xdc; sym_branch hcbzM
      · have hm0 := cbz_zero_of_lt hm63 hcbzM
        subst hm0; simp only [↓reduceIte, emp_sepConj]; rw [← h50, ← h58, ← h48]
        refine reaches_bupd_in (forget_vec_hdr24 ((pbPtr + 0x30#64) + 24#64) 0#64 bufMk lenMk hm24)
          (by sep_frame; exact Entails.rfl) ?_
        rw [h48]
        refine reaches_merge_uninit_in (pbPtr + 0x30#64) 0x18 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
        have h60 : (pbPtr + 0x30#64) + 0x30#64 = pbPtr + 0x60#64 := by rw [BitVec.add_assoc]; rfl
        rw [← h60]
        refine reaches_merge_uninit_in (pbPtr + 0x30#64) 0x30 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine jump_join (htail_ec _ ?_ rfl rfl) (by sep_perm)
        exact csAboveX22_step hcs_d8 _
      · have hm0 := cbz_ne_zero hcbzM
        simp only [hm0, ↓reduceIte]
        have _hvene8 := hpl.ven_ek_sent_ct1 0xe8 (by decide)
        sym_steps to 0xe8; have hdeallocM := dealloc_no_refund_ok deps bufMk capMk physAvail slotsAvail
        sym_call hdeallocM; rw [← h50, ← h58, ← h48]
        refine reaches_bupd_in (forget_vec_hdr24 ((pbPtr + 0x30#64) + 24#64) (BitVec.ofNat 64 capMk) bufMk lenMk hm24)
          (by sep_frame; exact Entails.rfl) ?_
        rw [h48]
        refine reaches_merge_uninit_in (pbPtr + 0x30#64) 0x18 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
        have h60 : (pbPtr + 0x30#64) + 0x30#64 = pbPtr + 0x60#64 := by rw [BitVec.add_assoc]; rfl
        rw [← h60]
        refine reaches_merge_uninit_in (pbPtr + 0x30#64) 0x30 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine jump_join (htail_ec _ ?_ rfl rfl) (by sep_perm)
        exact csAboveX22_after_call hcs_d8 ‹_›

set_option maxHeartbeats 400000 in
theorem ek_sent_ct1_received_from_pb_atom_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (outPtr pbPtr : BitVec 64) (pb : V1State.Unchunked.EkSentCt1Received)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvFromPbAtom pl)
    (hmax : OptAuthMaxOk pb.auth ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys_ge : ekSentCt1RecvFromPbPhysNeed deps pb ≤ physNeed := by omega)
    (hslots_ge : ekSentCt1RecvFromPbSlotsNeed deps pb ≤ slotsNeed := by omega)
    (hstack_ge : ekSentCt1RecvFromPbStackNeed deps ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr ekSentCt1RecvFromPbAtom.id) ctx
      (ekSentCt1RecvFromPbSpec F m.Heap m.Block outPtr pbPtr pb
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq
    (spec := ekSentCt1RecvFromPbSpec F m.Heap m.Block outPtr pbPtr pb
      physAvail slotsAvail (ekSentCt1RecvFromPbPhysNeed deps pb)
      (ekSentCt1RecvFromPbSlotsNeed deps pb) (ekSentCt1RecvFromPbStackNeed deps))
    hstack_ge
    (fun rb => by
      dsimp only [ekSentCt1RecvFromPbSpec]
      apply pure_sepConj_elim_left; intro ⟨h0, h1, h2, h3, hp, hs⟩
      exact pure_sepConj_intro_left ⟨h0, h1, h2, h3, by omega, by omega⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [ekSentCt1RecvFromPbSpec]
      apply sepExists_elim; intro pa; apply sepExists_elim; intro sa
      apply pure_sepConj_elim_left; intro ⟨hp, hs⟩
      refine Entails.trans ?_ (sepExists_intro _ pa)
      refine Entails.trans ?_ (sepExists_intro _ sa)
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl)
    ?_
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [ekSentCt1RecvFromPbSpec, ekSentCt1RecvFromPbStackNeed]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hout_bnd, hpb_bnd, hpa, hsa⟩ => ?_
  subst hx0 hx1
  set outPtr := rb.x0; set pbPtr := rb.x1
  sym_open_inv [UnchunkedEkSentCt1ReceivedPBOwn]
  refine open_byteVec_in m pbPtr pb.dk (by sep_frame; exact Entails.rfl)
    fun capDk bufDk hdk24 hdk_le hdk_cap63 hdk_ne hdk_bnd => ?_
  refine open_byteVec_in m (pbPtr + 0x18#64) pb.ct1 (by sep_frame; exact Entails.rfl)
    fun capCt1 bufCt1 hct1_24 hct1_le hct1_cap63 hct1_ne hct1_bnd => ?_
  have h20 : (pbPtr + 0x18#64) + 8#64 = pbPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  have h28 : (pbPtr + 0x18#64) + 16#64 = pbPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  rw [h20, h28]
  sym_stack_alloc 0x90
  have hsp90 : 0x90 ≤ rb.sp.toNat := by assumption
  have hsp_al : (rb.sp - 0x90#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp90)]
    change (rb.sp.toNat - 0x90) % 16 = 0; omega
  sym_steps to 0x20
  simp only [Nat.add_sub_cancel_left, BitVec.add_assoc]
  sym_branch hne_dk
  · have hdk_ne_sz : pb.dk.length ≠ DECAPSULATION_KEY_SIZE := cmp_bne_ne hne_dk
    have herr_eq : EkSentCt1Received.from_pb (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      unfold EkSentCt1Received.from_pb; simp [hdk_ne_sz]
    rw [← h20, ← h28]
    refine reaches_bupd_in
      (pack_dropVecSlot_raw m pbPtr pb.dk capDk bufDk hdk24 hdk_le hdk_cap63 hdk_ne hdk_bnd)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in
      (pack_dropVecSlot_raw m (pbPtr + 0x18#64) pb.ct1 capCt1 bufCt1 hct1_24 hct1_le hct1_cap63 hct1_ne hct1_bnd)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 (pbPtr + 0x60#64) pb.epoch) (by sep_frame; exact Entails.rfl) ?_
    refine jump_join
      (ekSentCt1_err_b0 m deps rb _ outPtr pbPtr pb physAvail slotsAvail
        hpl hcode hsp hsp90 hout_bnd hpb_bnd herr_eq ?_ rfl rfl rfl) (by sep_perm)
    exact csAboveX22_step (rb := rb) {} _
  · have hdk_eq_sz : pb.dk.length = DECAPSULATION_KEY_SIZE :=
      cmp_bne_eq_of_lt (by omega) (by decide) hne_dk
    sym_steps to 0x2c; sym_branch hne_ct1
    · have hct1_ne_sz : pb.ct1.length ≠ CIPHERTEXT1_SIZE := cmp_bne_ne hne_ct1
      have herr_eq : EkSentCt1Received.from_pb (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        unfold EkSentCt1Received.from_pb; simp [hdk_eq_sz, hct1_ne_sz]
      rw [← h20, ← h28]
      refine reaches_bupd_in
        (pack_dropVecSlot_raw m pbPtr pb.dk capDk bufDk hdk24 hdk_le hdk_cap63 hdk_ne hdk_bnd)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in
        (pack_dropVecSlot_raw m (pbPtr + 0x18#64) pb.ct1 capCt1 bufCt1 hct1_24 hct1_le hct1_cap63 hct1_ne hct1_bnd)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in (forget_u64 (pbPtr + 0x60#64) pb.epoch) (by sep_frame; exact Entails.rfl) ?_
      refine jump_join
        (ekSentCt1_err_b0 m deps rb _ outPtr pbPtr pb physAvail slotsAvail
          hpl hcode hsp hsp90 hout_bnd hpb_bnd herr_eq ?_ rfl rfl rfl) (by sep_perm)
      exact csAboveX22_step (rb := rb) {} _
    · have hct1_eq_sz : pb.ct1.length = CIPHERTEXT1_SIZE :=
        cmp_bne_eq_of_lt (by omega) (by decide) hne_ct1
      set postGoal : BitVec 64 → SepProp := fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb.sp (0x90 + Nat.max deps.authStackNeed deps.deallocSN) ∗
          (∃ₛ physAfter slotsAfter : Nat,
            ⌜physAvail - ekSentCt1RecvFromPbPhysNeed deps pb ≤ physAfter ∧
              slotsAvail - ekSentCt1RecvFromPbSlotsNeed deps pb ≤ slotsAfter⌝ ∗
            EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full
              (EkSentCt1Received.from_pb (spqrAuthApi F) pb) ∗
            ptsToUninit pbPtr 0x68 ∗ m.Heap physAfter slotsAfter)
      cases hauth : pb.auth with
      | none =>
        have herr_eq : EkSentCt1Received.from_pb (spqrAuthApi F) pb = .error (.err .stateDecode) := by
          unfold EkSentCt1Received.from_pb; simp [hdk_eq_sz, hct1_eq_sz, hauth]
        refine open_optProtoAuth_none_in m.Block (pbPtr + 0x30#64) (by sep_frame; exact Entails.rfl)
          fun authTail ha48 hatail => ?_
        refine materialize_err_in outPtr 0x68 72 (by decide) rfl (by sep_frame; exact Entails.rfl)
          fun bs23 tail h23 htail => ?_
        sym_steps to 0x138
        refine reaches_rw_in (pack_ekSentCt1_err (F := F) m.Block outPtr bs23 tail hout_bnd h23 htail)
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in (reclaim_ite_buf m bufDk pb.dk capDk hdk_le (by omega))
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in (reclaim_ite_buf m bufCt1 pb.ct1 capCt1 hct1_le (by omega))
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in (forget_optProtoAuth_none (pbPtr + 0x30#64) authTail ha48 hatail)
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in (forget_u64 (pbPtr + 0x60#64) pb.epoch) (by sep_frame; exact Entails.rfl) ?_
        have h60 : (pbPtr + 0x30#64) + 0x30#64 = pbPtr + 0x60#64 := by rw [BitVec.add_assoc]; rfl
        rw [← h60]
        refine reaches_merge_uninit_in (pbPtr + 0x30#64) 0x30 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
        suffices h148 : ∀ rb_148 : MachineRegs,
            CsAboveX22 rb rb_148 → rb_148.sp = rb.sp - 0x90#64 → rb_148.x19 = pbPtr →
            Reaches onExit (pl.atomAddr ekSentCt1RecvFromPbAtom.id + 0x148#64)
              (ctx ∗ regsOwn rb_148 ∗
                StackBelow (rb.sp - 0x90#64) (Nat.max deps.authStackNeed deps.deallocSN) ∗
                ptsToUninit pbPtr 0x18 ∗
                ptsToUninit (rb.sp - 0x90#64) 0x60 ∗
                ptsTo ((rb.sp - 0x90#64) + 0x60#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
                ptsTo ((rb.sp - 0x90#64) + 0x70#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
                ptsTo ((rb.sp - 0x90#64) + 0x80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
                EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full (.error (.err .stateDecode)) ∗
                ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capCt1) ∗
                ptsToU64 (pbPtr + 0x20#64) .full bufCt1 ∗
                ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
                (if capCt1 = 0 then emp else ptsToUninit bufCt1 capCt1 ∗ m.Block bufCt1 capCt1) ∗
                ptsToUninit (pbPtr + 0x30#64) 0x38 ∗ m.Heap physAvail slotsAvail) postGoal by
          sym_branch hcbzD
          · have hd0 := cbz_zero_of_lt hdk_cap63 hcbzD
            subst hd0; simp only [↓reduceIte, emp_sepConj]
            refine reaches_bupd_in (forget_vec_hdr24 pbPtr 0#64 bufDk _ hdk24)
              (by sep_frame; exact Entails.rfl) ?_
            refine jump_join (h148 _ ?_ rfl rfl) (by sep_perm)
            exact csAboveX22_step (rb := rb) {} _
          · have hd0 := cbz_ne_zero hcbzD
            simp only [hd0, ↓reduceIte]
            have _hven144 := hpl.ven_ek_sent_ct1 0x144 (by decide)
            sym_steps to 0x144; have hdeallocD := dealloc_no_refund_ok deps bufDk capDk physAvail slotsAvail
            sym_call hdeallocD
            refine reaches_bupd_in (forget_vec_hdr24 pbPtr (BitVec.ofNat 64 capDk) bufDk _ hdk24)
              (by sep_frame; exact Entails.rfl) ?_
            refine jump_join (h148 _ ?_ rfl rfl) (by sep_perm)
            exact csAboveX22_after_call (rb := rb) {} ‹_›
        intro rb_148 hcs_148 hsp_148 hx19_148
        unfold CsAboveX22 at hcs_148
        conv in regsOwn _ => rw [regs_with_sp_x19 hsp_148 hx19_148]
        sym_steps to 0x14c; sym_branch hcbnzC
        · have hc0 := cbnz_ne_zero hcbnzC
          simp only [hc0, ↓reduceIte]
          have _hven124 := hpl.ven_ek_sent_ct1 0x124 (by decide)
          sym_steps to 0x124; rw [← h20, ← h28]
          refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x18#64) (BitVec.ofNat 64 capCt1) bufCt1 _ hct1_24)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in pbPtr 0x18 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in pbPtr 0x30 0x38 (by decide) (by sep_frame; exact Entails.rfl) ?_
          sym_stack_free; dsimp only [postGoal]; rw [herr_eq, Nat.add_comm 0x90]
          have hdeallocC := dealloc_no_refund_ok deps bufCt1 capCt1 physAvail slotsAvail
          sym_call hdeallocC; sep_cancel
          refine Entails.trans ?_ (sepExists_intro _ physAvail)
          refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
          exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_perm)
        · have hc0 := cbnz_zero_of_lt hct1_cap63 hcbnzC
          subst hc0; simp only [↓reduceIte, emp_sepConj]; sym_steps to 0x160
          rw [← h20, ← h28]
          refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x18#64) 0#64 bufCt1 _ hct1_24)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in pbPtr 0x18 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in pbPtr 0x30 0x38 (by decide) (by sep_frame; exact Entails.rfl) ?_
          sym_stack_free; dsimp only [postGoal]; rw [herr_eq]; sym_ret
          refine Entails.trans ?_ (Carbon.bupd_intro _)
          refine Entails.trans ?_ (sepExists_intro _ physAvail)
          refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
          exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_perm)
      | some a =>
        have hok_eq : EkSentCt1Received.from_pb (spqrAuthApi F) pb =
            .ok { epoch := pb.epoch, auth := Authenticator.fromPb a, dk := pb.dk, ct1 := pb.ct1 } := by
          unfold EkSentCt1Received.from_pb spqrAuthApi; simp [hdk_eq_sz, hct1_eq_sz, hauth]
        dsimp only [ekSentCt1RecvFromPbPhysNeed, ekSentCt1RecvFromPbSlotsNeed] at hpa hsa ⊢
        simp only [hauth] at hpa hsa hmax ⊢
        obtain ⟨hr_max, hm_max⟩ := auth_keys_le_max_of_phys (Nat.le_trans (deps.auth_phys_ge a) hpa) hmax
        dsimp only [OptProtoAuthenticatorOwn]
        refine open_protoAuth_in m.Block (pbPtr + 0x30#64) a (by sep_frame; exact Entails.rfl) fun ha48 => ?_
        refine open_byteVec_in m (pbPtr + 0x30#64) a.rootKey (by sep_frame; exact Entails.rfl)
          fun capRk bufRk hr24 hr_le hrcap63 hrne hrbnd => ?_
        refine open_byteVec_in m ((pbPtr + 0x30#64) + 24#64) a.macKey (by sep_frame; exact Entails.rfl)
          fun capMk bufMk hm24 hm_le hmcap63 hmne hmbnd => ?_
        sym_steps to 0x3c; sym_branch hcmn
        · exfalso; exact ofNat64_ne_nicheMinus1 hrcap63 ((cmn_minus1_beq_iff _).mp hcmn)
        · have _hven4c := hpl.ven_ek_sent_ct1 0x4c (by decide)
          have hsp_sub_toNat : (rb.sp - 0x90#64).toNat = rb.sp.toNat - 0x90 := by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp90)]; rfl
          have hsp_auth_bnd : (rb.sp - 0x90#64).toNat + 0x30 ≤ 2 ^ 64 := by
            have := rb.sp.isLt; omega
          rw [ptsToUninit_add (addr := rb.sp - 0x90#64) (m := 0x30) (n := 0x30) (by decide)]
          sym_steps to 0x4c
          refine reaches_rw_in
            (split_byteVec_half m (pbPtr + 0x30#64) a.rootKey capRk bufRk hr24 hr_le hrcap63 hrne hrbnd)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_rw_in
            (split_byteVec_half m ((pbPtr + 0x30#64) + 24#64) a.macKey capMk bufMk hm24 hm_le hmcap63 hmne hmbnd)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_rw_in
            (show (SpqrByteVecOwn m.Block (pbPtr + 0x30#64) dqHalf a.rootKey ∗
                SpqrByteVecOwn m.Block ((pbPtr + 0x30#64) + 24#64) dqHalf a.macKey) ⊢
                ProtoAuthenticatorOwn m.Block (pbPtr + 0x30#64) dqHalf a from
              pure_sepConj_intro_left ha48 Entails.rfl)
            (by sep_frame; exact Entails.rfl) ?_
          have hcall_auth := deps.auth_from_pb_ok (rb.sp - 0x90#64) (pbPtr + 0x30#64) dqHalf a
            physAvail slotsAvail hr_max hm_max
          have hpure_auth :
              (rb.sp - 0x90#64).toNat + 0x30 ≤ 2 ^ 64 ∧ (pbPtr + 0x30#64).toNat + 0x30 ≤ 2 ^ 64 ∧
                deps.authPhysNeed a ≤ physAvail ∧ deps.authSlotsNeed a ≤ slotsAvail :=
            ⟨hsp_auth_bnd, ha48, hpa, hsa⟩
          sym_call hcall_auth
          have hcs_call := ‹CalleeSavedPreserved _ _›
          refine open_authCall_post_in m (rb.sp - 0x90#64) (pbPtr + 0x30#64) dqHalf a
            physAvail slotsAvail (deps.authPhysNeed a) (deps.authSlotsNeed a)
            (by sep_frame; exact Entails.rfl) fun pa1 sa1 hpa1 hsa1 => ?_
          refine open_auth_in m.Block (rb.sp - 0x90#64) (Authenticator.fromPb a)
            (by sep_frame; exact Entails.rfl) fun _ => ?_
          refine open_byteVec_in m (rb.sp - 0x90#64) (Authenticator.fromPb a).rootKey
            (by sep_frame; exact Entails.rfl)
            fun capOrk bufOrk hork24 hork_le hork63 hork_ne hork_bnd => ?_
          refine open_byteVec_in m ((rb.sp - 0x90#64) + 24#64) (Authenticator.fromPb a).macKey
            (by sep_frame; exact Entails.rfl)
            fun capOmk bufOmk homk24 homk_le homk63 homk_ne homk_bnd => ?_
          refine reaches_rw_in
            (show ProtoAuthenticatorOwn m.Block (pbPtr + 0x30#64) dqHalf a ⊢
                SpqrByteVecOwn m.Block (pbPtr + 0x30#64) dqHalf a.rootKey ∗
                  SpqrByteVecOwn m.Block ((pbPtr + 0x30#64) + 24#64) dqHalf a.macKey from
              pure_sepConj_elim_left fun _ => Entails.rfl)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in
            (rejoin_byteVec_half_reclaim m (pbPtr + 0x30#64) a.rootKey capRk bufRk hr_le hrcap63 hrbnd)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in
            (rejoin_byteVec_half_reclaim m ((pbPtr + 0x30#64) + 24#64) a.macKey capMk bufMk hm_le hmcap63 hmbnd)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_u64 (pbPtr + 0x60#64) pb.epoch) (by sep_frame; exact Entails.rfl) ?_
          have hsp20 : ((rb.sp - 0x90#64) + 24#64) + 8#64 = (rb.sp - 0x90#64) + 0x20#64 := by
            rw [BitVec.add_assoc]; rfl
          have hsp28 : ((rb.sp - 0x90#64) + 24#64) + 16#64 = (rb.sp - 0x90#64) + 0x28#64 := by
            rw [BitVec.add_assoc]; rfl
          have hpb38 : (pbPtr + 0x30#64) + 8#64 = pbPtr + 0x38#64 := by rw [BitVec.add_assoc]; rfl
          have hpb40 : (pbPtr + 0x30#64) + 16#64 = pbPtr + 0x40#64 := by rw [BitVec.add_assoc]; rfl
          have hpb48 : (pbPtr + 0x30#64) + 24#64 = pbPtr + 0x48#64 := by rw [BitVec.add_assoc]; rfl
          have hpb50 : (pbPtr + 0x48#64) + 8#64 = pbPtr + 0x50#64 := by rw [BitVec.add_assoc]; rfl
          have hpb58 : (pbPtr + 0x48#64) + 16#64 = pbPtr + 0x58#64 := by rw [BitVec.add_assoc]; rfl
          rw [hpb48, hpb38, hpb40, hpb50, hpb58, hsp20, hsp28]
          sym_steps to 0x70
          refine reaches_rw_in (merge_4u64 ((rb.sp - 0x90#64) + 16#64) _ _ _ _)
            (by simp only [BitVec.add_assoc]; sep_frame; exact Entails.rfl) ?_
          sym_steps to 0x80
          simp only [split_ptsTo256, split_ptsTo128, BitVec.add_assoc]
          refine reaches_rw_in (merge_4u64 ((rb.sp - 0x90#64) + 0x40#64) _ _ _ _)
            (by simp only [BitVec.add_assoc]; sep_frame; exact Entails.rfl) ?_
          sym_steps to 0x8c
          dsimp only [outPtr, pbPtr]
          simp only [split_ptsTo256, split_ptsTo128, BitVec.add_assoc]
          refine reaches_rw_in
            (pack_auth_hdrs m outPtr (Authenticator.fromPb a) capOrk bufOrk capOmk bufOmk
              (by omega) hork_le hork63 hork_ne hork_bnd homk_le homk63 homk_ne homk_bnd)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_rw_in
            (by
              have hp := pack_byteVec_hdr m (outPtr + 0x30#64) pb.dk capDk bufDk
                (add_ofNat_bound hout_bnd (by decide)) hdk_le hdk_cap63 hdk_ne hdk_bnd
              simpa only [BitVec.add_assoc] using hp)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_rw_in
            (by
              have hp := pack_byteVec_hdr m (outPtr + 0x48#64) pb.ct1 capCt1 bufCt1
                (add_ofNat_bound hout_bnd (by decide)) hct1_le hct1_cap63 hct1_ne hct1_bnd
              simpa only [BitVec.add_assoc] using hp)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_rw_in
            (show (AuthenticatorOwn m.Block outPtr .full (Authenticator.fromPb a) ∗
                SpqrByteVecOwn m.Block (outPtr + 0x30#64) .full pb.dk ∗
                SpqrByteVecOwn m.Block (outPtr + 0x48#64) .full pb.ct1 ∗
                ptsToU64 (outPtr + 0x60#64) .full pb.epoch) ⊢
              EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full
                (.ok { epoch := pb.epoch, auth := Authenticator.fromPb a, dk := pb.dk, ct1 := pb.ct1 }) from
              pure_sepConj_intro_left hout_bnd Entails.rfl)
            (by sep_frame; exact Entails.rfl) ?_
          have hf_ork := forget_vec_hdr24 (rb.sp - 0x90#64) (BitVec.ofNat 64 capOrk) bufOrk
            (BitVec.ofNat 64 (Authenticator.fromPb a).rootKey.length) hork24
          have hf_omk := forget_vec_hdr24 ((rb.sp - 0x90#64) + 24#64) (BitVec.ofNat 64 capOmk) bufOmk
            (BitVec.ofNat 64 (Authenticator.fromPb a).macKey.length) homk24
          have hf_dk := forget_vec_hdr24 pbPtr (BitVec.ofNat 64 capDk) bufDk
            (BitVec.ofNat 64 pb.dk.length) hdk24
          have hf_ct1 := forget_vec_hdr24 (pbPtr + 0x18#64) (BitVec.ofNat 64 capCt1) bufCt1
            (BitVec.ofNat 64 pb.ct1.length) hct1_24
          simp only [BitVec.add_assoc] at hf_omk hf_ct1
          refine reaches_bupd_in hf_ork (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in hf_omk (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in (rb.sp - 0x90#64) 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine forget_merge_u64_in (rb.sp - 0x90#64) 48 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine forget_merge_u64_in (rb.sp - 0x90#64) 56 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine forget_merge_u64_in (rb.sp - 0x90#64) 64 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine forget_merge_u64_in (rb.sp - 0x90#64) 72 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine forget_merge_u64_in (rb.sp - 0x90#64) 80 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine forget_merge_u64_in (rb.sp - 0x90#64) 88 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in hf_dk (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in hf_ct1 (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit_in pbPtr 0x18 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
          suffices ha0 : ∀ rb_a0 : MachineRegs,
              CsAboveX22 rb rb_a0 → rb_a0.sp = rb.sp - 0x90#64 → rb_a0.x19 = pbPtr →
              Reaches onExit (pl.atomAddr ekSentCt1RecvFromPbAtom.id + 0xa0#64)
                (ctx ∗ regsOwn rb_a0 ∗
                  StackBelow (rb.sp - 0x90#64) (Nat.max deps.authStackNeed deps.deallocSN) ∗
                  ptsToUninit pbPtr 0x48 ∗
                  ptsToUninit (rb.sp - 0x90#64) 0x60 ∗
                  ptsTo ((rb.sp - 0x90#64) + 0x60#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
                  ptsTo ((rb.sp - 0x90#64) + 0x70#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
                  ptsTo ((rb.sp - 0x90#64) + 0x80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
                  EkSentCt1ReceivedResultOwn (F := F) m.Block outPtr .full
                    (.ok { epoch := pb.epoch, auth := Authenticator.fromPb a, dk := pb.dk, ct1 := pb.ct1 }) ∗
                  ptsToU64 (pbPtr + 0x48#64) .full (BitVec.ofNat 64 capMk) ∗
                  ptsToU64 (pbPtr + 0x50#64) .full bufMk ∗
                  ptsToU64 (pbPtr + 0x58#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
                  (if capMk = 0 then emp else ptsToUninit bufMk capMk ∗ m.Block bufMk capMk) ∗
                  ptsToUninit (pbPtr + 0x60#64) 8 ∗ m.Heap pa1 sa1) postGoal by
            sym_branch hcbzRk
            · have hr0 := cbz_zero_of_lt hrcap63 hcbzRk
              subst hr0; simp only [↓reduceIte, emp_sepConj]; rw [← hpb38, ← hpb40]
              refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x30#64) 0#64 bufRk _ hr24)
                (by sep_frame; exact Entails.rfl) ?_
              refine reaches_merge_uninit_in pbPtr 0x30 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
              refine jump_join (ha0 _ ?_ rfl rfl) (by sep_perm)
              exact csAboveX22_after_call (rb := rb) {} hcs_call
            · have hr0 := cbz_ne_zero hcbzRk
              simp only [hr0, ↓reduceIte]
              have _hven9c := hpl.ven_ek_sent_ct1 0x9c (by decide)
              sym_steps to 0x9c; have hdeallocRk := dealloc_no_refund_ok deps bufRk capRk pa1 sa1
              sym_call hdeallocRk; rw [← hpb38, ← hpb40]
              refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x30#64) (BitVec.ofNat 64 capRk) bufRk _ hr24)
                (by sep_frame; exact Entails.rfl) ?_
              refine reaches_merge_uninit_in pbPtr 0x30 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
              refine jump_join (ha0 _ ?_ rfl rfl) (by sep_perm)
              have hcs2 := ‹CalleeSavedPreserved _ _›
              exact {
                x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl
                d8_eq := hcs2.d8_eq.trans hcs_call.d8_eq, d9_eq := hcs2.d9_eq.trans hcs_call.d9_eq
                d10_eq := hcs2.d10_eq.trans hcs_call.d10_eq, d11_eq := hcs2.d11_eq.trans hcs_call.d11_eq
                d12_eq := hcs2.d12_eq.trans hcs_call.d12_eq, d13_eq := hcs2.d13_eq.trans hcs_call.d13_eq
                d14_eq := hcs2.d14_eq.trans hcs_call.d14_eq, d15_eq := hcs2.d15_eq.trans hcs_call.d15_eq }
          intro rb_a0 hcs_a0 hsp_a0 hx19_a0
          unfold CsAboveX22 at hcs_a0
          conv in regsOwn _ => rw [regs_with_sp_x19 hsp_a0 hx19_a0]
          sym_steps to 0xa4; sym_branch hcbzMk
          · have hm0 := cbz_zero_of_lt hmcap63 hcbzMk
            subst hm0; simp only [↓reduceIte, emp_sepConj]; sym_steps to 0x160
            rw [← hpb50, ← hpb58, ← hpb48]
            refine reaches_bupd_in (forget_vec_hdr24 ((pbPtr + 0x30#64) + 24#64) 0#64 bufMk _ hm24)
              (by sep_frame; exact Entails.rfl) ?_
            rw [hpb48]
            refine reaches_merge_uninit_in pbPtr 0x48 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
            refine reaches_merge_uninit_in pbPtr 0x60 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
            sym_stack_free; dsimp only [postGoal, outPtr, pbPtr]; rw [hok_eq]; sym_ret
            refine Entails.trans ?_ (Carbon.bupd_intro _)
            refine Entails.trans ?_ (sepExists_intro _ pa1)
            refine Entails.trans ?_ (sepExists_intro _ sa1)
            exact pure_sepConj_intro_left
              ⟨by simp only [ekSentCt1RecvFromPbPhysNeed, hauth]; omega,
               by simp only [ekSentCt1RecvFromPbSlotsNeed, hauth]; omega⟩ (by sep_perm)
          · have hm0 := cbz_ne_zero hcbzMk
            simp only [hm0, ↓reduceIte]
            have _hven124 := hpl.ven_ek_sent_ct1 0x124 (by decide)
            sym_steps to 0x124; rw [← hpb50, ← hpb58, ← hpb48]
            refine reaches_bupd_in (forget_vec_hdr24 ((pbPtr + 0x30#64) + 24#64) (BitVec.ofNat 64 capMk) bufMk _ hm24)
              (by sep_frame; exact Entails.rfl) ?_
            rw [hpb48]
            refine reaches_merge_uninit_in pbPtr 0x48 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
            refine reaches_merge_uninit_in pbPtr 0x60 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
            sym_stack_free; dsimp only [postGoal, outPtr, pbPtr]; rw [hok_eq, Nat.add_comm 0x90]
            have hdeallocMk := dealloc_no_refund_ok deps bufMk capMk pa1 sa1
            sym_call hdeallocMk; sep_cancel
            refine Entails.trans ?_ (sepExists_intro _ pa1)
            refine Entails.trans ?_ (sepExists_intro _ sa1)
            exact pure_sepConj_intro_left
              ⟨by simp only [ekSentCt1RecvFromPbPhysNeed, hauth]; omega,
               by simp only [ekSentCt1RecvFromPbSlotsNeed, hauth]; omega⟩ (by sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked
