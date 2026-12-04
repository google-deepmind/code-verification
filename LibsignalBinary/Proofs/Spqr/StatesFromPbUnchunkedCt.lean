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
# SPQR v1.6.0 `unchunked::Ct1Sent::from_pb` (`StatesFromPbUnchunkedCt`)

Defines `ct1SentFromPbSpec` and proves `0-sorry` `ct1_sent_from_pb_atom_ok`
(`Ct1Sent::from_pb`, `108` insns, `0x80` B) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunkedCt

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
  HEADER_SIZE ENCAPSULATION_STATE_SIZE CIPHERTEXT1_SIZE
  spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn ProtoAuthenticatorOwn
  reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn UnchunkedCt1SentPBOwn UnchunkedCt1SentEkReceivedPBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedCt1SentOwn Ct1SentResultOwn
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
  authFromPbCallSpec_frameX16 authFromPbCallSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  ct1SentFromPbAtom authFromPbAtom dropGluePbCt1SentEkRecvAtom
  SpqrStatesFromPbPlacement SpqrStatesFromPbDeps
  OptAuthMaxOk auth_keys_le_max_of_phys
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_ok forget_vec_hdr24 pack_stateDecode_err
  ofNat64_ne_nicheMinus1 add_ofNat_bound unchunkedCt1SentPB_eq_ct1SentEkRecvPB
  DropVecSlot spqrByteVecOwn_to_dropVecSlot
  dqHalf split_byteVec_half rejoin_byteVec_half_reclaim
  pack_byteVec_hdr pack_dropVecSlot_raw
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  CsAboveX22 regs_with_sp_x19 regs_with_sp_x19_x0 csAboveX22_step csAboveX22_after_call jump_join
  cbz_zero_of_lt cbz_ne_zero cmp_bne_ne cmp_bne_eq_of_lt cmn_minus1_beq_iff
  reaches_bupd_in reaches_rw_in reaches_merge_uninit_in
  open_dropVecSlot_in open_byteVec_in materialize_err_in
  open_optProtoAuth_none_in open_protoAuth_in open_auth_in open_authCall_post_in
  forget_optProtoAuth_none forget_u64 forget_merge_u64_in
  split_ptsTo256 split_ptsTo128 split_ptsTo64_pair pack_auth_hdrs
)

attribute [local simp]
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
  authFromPbCallSpec_frameX16 authFromPbCallSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-! ## 1. `Ct1Sent::from_pb` `AbiSpec` & Cost Helpers -/

@[expose] def ct1SentFromPbPhysNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (pb : V1State.Unchunked.Ct1Sent) : Nat :=
  match pb.auth with | none => 0 | some a => deps.authPhysNeed a

@[expose] def ct1SentFromPbSlotsNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (pb : V1State.Unchunked.Ct1Sent) : Nat :=
  match pb.auth with | none => 0 | some a => deps.authSlotsNeed a

@[expose] def ct1SentFromPbStackNeed {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) : Nat :=
  0xb0 + max (max deps.authStackNeed deps.deallocSN) deps.dropPbCt1EkSN

/-- Internal Rust ABI contract for `Ct1Sent::from_pb(outPtr @ x0, pbPtr @ x1)`. -/
@[expose] def ct1SentFromPbSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : V1State.Unchunked.Ct1Sent)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = pbPtr ∧
      outPtr.toNat + 0x80 ≤ 2 ^ 64 ∧ pbPtr.toNat + 0x80 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x80 ∗
    UnchunkedCt1SentPBOwn block pbPtr .full pb ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      Ct1SentResultOwn (F := F) block outPtr .full (Ct1Sent.from_pb (spqrAuthApi F) pb) ∗
      ptsToUninit pbPtr 0x80 ∗
      heap physAfter slotsAfter

@[simp]
theorem ct1SentFromPbSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : V1State.Unchunked.Ct1Sent)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (ct1SentFromPbSpec F heap block outPtr pbPtr pb
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem ct1SentFromPbSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr pbPtr : BitVec 64) (pb : V1State.Unchunked.Ct1Sent)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) :
    (ct1SentFromPbSpec F heap block outPtr pbPtr pb
      physAvail slotsAvail physNeed slotsNeed stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem pack_ct1Sent_err {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (bs23 tail : List (BitVec 8))
    (hbnd : outPtr.toNat + 0x80 ≤ 2 ^ 64) (h23 : bs23.length = 23) (htail : tail.length = 96) :
    (ptsToU64 outPtr .full vecNoneNicheWord ∗ ptsToU8 (outPtr + 8#64) .full 0#8 ∗
      ptsTo (outPtr + 9#64) .full bs23 ∗ ptsTo (outPtr + 0x20#64) .full tail) ⊢
      Ct1SentResultOwn (F := F) block outPtr .full (.error (.err .stateDecode)) := by
  have herr_bnd : (outPtr + 8#64).toNat + 0x18 ≤ 2 ^ 64 := add_ofNat_bound hbnd (by decide)
  have h9 : (outPtr + 8#64) + 1#64 = outPtr + 9#64 := by rw [BitVec.add_assoc]; rfl
  have herr := pack_stateDecode_err (outPtr + 8#64) bs23 herr_bnd h23
  rw [h9] at herr; dsimp only [Ct1SentResultOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine pure_sepConj_intro_left ⟨hbnd, htail⟩ ?_
  sep_rw [herr]; sep_cancel

/-! ## 2. Deliverable 1: `Ct1Sent::from_pb` (`ct1_sent_from_pb_atom_ok`) -/

set_option maxHeartbeats 400000 in
private theorem ct1Sent_err_ec {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb rb_ec : MachineRegs) (outPtr pbPtr : BitVec 64)
    (pb : V1State.Unchunked.Ct1Sent) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
    (hsp : rb.sp.toNat % 16 = 0) (hspB0 : 0xb0 ≤ rb.sp.toNat)
    (hout_bnd : outPtr.toNat + 0x80 ≤ 2 ^ 64) (hpb_bnd : pbPtr.toNat + 0x80 ≤ 2 ^ 64)
    (herr_eq : Ct1Sent.from_pb (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcs_ec : CsAboveX22 rb rb_ec)
    (hsp_ec : rb_ec.sp = rb.sp - 0xb0#64) (hx19_ec : rb_ec.x19 = pbPtr) (hx0_ec : rb_ec.x0 = outPtr) :
    let subSN := max (max deps.authStackNeed deps.deallocSN) deps.dropPbCt1EkSN
    Reaches onExit (pl.atomAddr ct1SentFromPbAtom.id + 0xec#64)
      (ctx ∗ regsOwn rb_ec ∗
        StackBelow (rb.sp - 0xb0#64) subSN ∗
        ptsToUninit (rb.sp - 0xb0#64) 0x80 ∗
        ptsTo ((rb.sp - 0xb0#64) + 0x80#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 0xb0#64) + 0x90#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo ((rb.sp - 0xb0#64) + 0xa0#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToUninit outPtr 0x80 ∗
        DropVecSlot m pbPtr ∗ DropVecSlot m (pbPtr + 0x18#64) ∗ DropVecSlot m (pbPtr + 0x30#64) ∗
        OptProtoAuthenticatorOwn m.Block (pbPtr + 0x48#64) .full pb.auth ∗
        ptsToUninit (pbPtr + 0x78#64) 8 ∗ m.Heap physAvail slotsAvail)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb.sp (0xb0 + subSN) ∗
          (∃ₛ physAfter slotsAfter : Nat,
            ⌜physAvail - ct1SentFromPbPhysNeed deps pb ≤ physAfter ∧
              slotsAvail - ct1SentFromPbSlotsNeed deps pb ≤ slotsAfter⌝ ∗
            Ct1SentResultOwn (F := F) m.Block outPtr .full
              (Ct1Sent.from_pb (spqrAuthApi F) pb) ∗
            ptsToUninit pbPtr 0x80 ∗ m.Heap physAfter slotsAfter)) := by
  intro subSN
  have _ := hpb_bnd
  have hsn_dealloc : deps.deallocSN ≤ subSN := by dsimp [subSN]; omega
  have hsp_al : (rb.sp - 0xb0#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hspB0)]
    change (rb.sp.toNat - 0xb0) % 16 = 0; omega
  set postGoal : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (0xb0 + subSN) ∗
      (∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - ct1SentFromPbPhysNeed deps pb ≤ physAfter ∧
          slotsAvail - ct1SentFromPbSlotsNeed deps pb ≤ slotsAfter⌝ ∗
        Ct1SentResultOwn (F := F) m.Block outPtr .full (Ct1Sent.from_pb (spqrAuthApi F) pb) ∗
        ptsToUninit pbPtr 0x80 ∗ m.Heap physAfter slotsAfter)
  have htail_128 : ∀ rb_128 : MachineRegs,
      CsAboveX22 rb rb_128 → rb_128.sp = rb.sp - 0xb0#64 → rb_128.x19 = pbPtr →
      Reaches onExit (pl.atomAddr ct1SentFromPbAtom.id + 0x128#64)
        (ctx ∗ regsOwn rb_128 ∗ StackBelow (rb.sp - 0xb0#64) subSN ∗
          ptsToUninit (rb.sp - 0xb0#64) 0x80 ∗
          ptsTo ((rb.sp - 0xb0#64) + 0x80#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
          ptsTo ((rb.sp - 0xb0#64) + 0x90#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
          ptsTo ((rb.sp - 0xb0#64) + 0xa0#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
          Ct1SentResultOwn (F := F) m.Block outPtr .full (.error (.err .stateDecode)) ∗
          DropVecSlot m pbPtr ∗ DropVecSlot m (pbPtr + 0x18#64) ∗ DropVecSlot m (pbPtr + 0x30#64) ∗
          ptsToUninit (pbPtr + 0x48#64) 0x38 ∗ m.Heap physAvail slotsAvail) postGoal := by
    intro rb_128 hcs_128 hsp_128 hx19_128
    refine open_dropVecSlot_in m pbPtr (by sep_frame; exact Entails.rfl)
      fun capH bufH lenH hh24 hh63 _ _ => ?_
    refine open_dropVecSlot_in m (pbPtr + 0x18#64) (by sep_frame; exact Entails.rfl)
      fun capE bufE lenE he24 he63 _ _ => ?_
    refine open_dropVecSlot_in m (pbPtr + 0x30#64) (by sep_frame; exact Entails.rfl)
      fun capC bufC lenC hc24 hc63 _ _ => ?_
    have he20 : (pbPtr + 0x18#64) + 8#64 = pbPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
    have he28 : (pbPtr + 0x18#64) + 16#64 = pbPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
    have hc38 : (pbPtr + 0x30#64) + 8#64 = pbPtr + 0x38#64 := by rw [BitVec.add_assoc]; rfl
    have hc40 : (pbPtr + 0x30#64) + 16#64 = pbPtr + 0x40#64 := by rw [BitVec.add_assoc]; rfl
    rw [he20, he28, hc38, hc40]
    suffices h13c : ∀ rb_13c : MachineRegs,
        CsAboveX22 rb rb_13c → rb_13c.sp = rb.sp - 0xb0#64 → rb_13c.x19 = pbPtr →
        Reaches onExit (pl.atomAddr ct1SentFromPbAtom.id + 0x13c#64)
          (ctx ∗ regsOwn rb_13c ∗ StackBelow (rb.sp - 0xb0#64) subSN ∗
            ptsToUninit pbPtr 0x18 ∗
            ptsToUninit (rb.sp - 0xb0#64) 0x80 ∗
            ptsTo ((rb.sp - 0xb0#64) + 0x80#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
            ptsTo ((rb.sp - 0xb0#64) + 0x90#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
            ptsTo ((rb.sp - 0xb0#64) + 0xa0#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
            Ct1SentResultOwn (F := F) m.Block outPtr .full (.error (.err .stateDecode)) ∗
            ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capE) ∗
            ptsToU64 (pbPtr + 0x20#64) .full bufE ∗ ptsToU64 (pbPtr + 0x28#64) .full lenE ∗
            (if capE = 0 then emp else ptsToUninit bufE capE ∗ m.Block bufE capE) ∗
            ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capC) ∗
            ptsToU64 (pbPtr + 0x38#64) .full bufC ∗ ptsToU64 (pbPtr + 0x40#64) .full lenC ∗
            (if capC = 0 then emp else ptsToUninit bufC capC ∗ m.Block bufC capC) ∗
            ptsToUninit (pbPtr + 0x48#64) 0x38 ∗ m.Heap physAvail slotsAvail) postGoal by
      conv in regsOwn _ => rw [regs_with_sp_x19 hsp_128 hx19_128]
      sym_steps to 0x12c; sym_branch hcbzH
      · have hh0 := cbz_zero_of_lt hh63 hcbzH
        subst hh0; simp only [↓reduceIte, emp_sepConj]
        refine reaches_bupd_in (forget_vec_hdr24 pbPtr 0#64 bufH lenH hh24)
          (by sep_frame; exact Entails.rfl) ?_
        refine jump_join (h13c _ ?_ rfl rfl) (by sep_perm)
        exact csAboveX22_step hcs_128 _
      · have hh0 := cbz_ne_zero hcbzH
        simp only [hh0, ↓reduceIte]
        have _hven138 := hpl.ven_ct1_sent 0x138 (by decide)
        sym_steps to 0x138; have hdeallocH := dealloc_no_refund_ok deps bufH capH physAvail slotsAvail
        sym_call hdeallocH
        refine reaches_bupd_in (forget_vec_hdr24 pbPtr (BitVec.ofNat 64 capH) bufH lenH hh24)
          (by sep_frame; exact Entails.rfl) ?_
        refine jump_join (h13c _ ?_ rfl rfl) (by sep_perm)
        exact csAboveX22_after_call hcs_128 ‹_›
    intro rb_13c hcs_13c hsp_13c hx19_13c
    suffices h150 : ∀ rb_150 : MachineRegs,
        CsAboveX22 rb rb_150 → rb_150.sp = rb.sp - 0xb0#64 → rb_150.x19 = pbPtr →
        Reaches onExit (pl.atomAddr ct1SentFromPbAtom.id + 0x150#64)
          (ctx ∗ regsOwn rb_150 ∗ StackBelow (rb.sp - 0xb0#64) subSN ∗
            ptsToUninit pbPtr 0x30 ∗
            ptsToUninit (rb.sp - 0xb0#64) 0x80 ∗
            ptsTo ((rb.sp - 0xb0#64) + 0x80#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
            ptsTo ((rb.sp - 0xb0#64) + 0x90#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
            ptsTo ((rb.sp - 0xb0#64) + 0xa0#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
            Ct1SentResultOwn (F := F) m.Block outPtr .full (.error (.err .stateDecode)) ∗
            ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capC) ∗
            ptsToU64 (pbPtr + 0x38#64) .full bufC ∗ ptsToU64 (pbPtr + 0x40#64) .full lenC ∗
            (if capC = 0 then emp else ptsToUninit bufC capC ∗ m.Block bufC capC) ∗
            ptsToUninit (pbPtr + 0x48#64) 0x38 ∗ m.Heap physAvail slotsAvail) postGoal by
      conv in regsOwn _ => rw [regs_with_sp_x19 hsp_13c hx19_13c]
      sym_steps to 0x140; sym_branch hcbzE
      · have he0 := cbz_zero_of_lt he63 hcbzE
        subst he0; simp only [↓reduceIte, emp_sepConj]; rw [← he20, ← he28]
        refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x18#64) 0#64 bufE lenE he24)
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in pbPtr 0x18 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine jump_join (h150 _ ?_ rfl rfl) (by sep_perm)
        exact csAboveX22_step hcs_13c _
      · have he0 := cbz_ne_zero hcbzE
        simp only [he0, ↓reduceIte]
        have _hven14c := hpl.ven_ct1_sent 0x14c (by decide)
        sym_steps to 0x14c; have hdeallocE := dealloc_no_refund_ok deps bufE capE physAvail slotsAvail
        sym_call hdeallocE; rw [← he20, ← he28]
        refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x18#64) (BitVec.ofNat 64 capE) bufE lenE he24)
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in pbPtr 0x18 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine jump_join (h150 _ ?_ rfl rfl) (by sep_perm)
        exact csAboveX22_after_call hcs_13c ‹_›
    intro rb_150 hcs_150 hsp_150 hx19_150
    unfold CsAboveX22 at hcs_150
    conv in regsOwn _ => rw [regs_with_sp_x19 hsp_150 hx19_150]
    sym_steps to 0x154; sym_branch hcbzC
    · have hc0 := cbz_zero_of_lt hc63 hcbzC
      subst hc0; simp only [↓reduceIte, emp_sepConj]; sym_steps to 0x184
      rw [← hc38, ← hc40]
      refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x30#64) 0#64 bufC lenC hc24)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in pbPtr 0x30 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in pbPtr 0x48 0x38 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_stack_free; dsimp only [postGoal]; rw [herr_eq]; sym_ret
      refine Entails.trans ?_ (Carbon.bupd_intro _)
      refine Entails.trans ?_ (sepExists_intro _ physAvail)
      refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_perm)
    · have hc0 := cbz_ne_zero hcbzC
      simp only [hc0, ↓reduceIte]
      have _hven170 := hpl.ven_ct1_sent 0x170 (by decide)
      sym_steps to 0x170; rw [← hc38, ← hc40]
      refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x30#64) (BitVec.ofNat 64 capC) bufC lenC hc24)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in pbPtr 0x30 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in pbPtr 0x48 0x38 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_stack_free; dsimp only [postGoal]; rw [herr_eq, Nat.add_comm 0xb0]
      have hdeallocC := dealloc_no_refund_ok deps bufC capC physAvail slotsAvail
      sym_call hdeallocC; sep_cancel
      refine Entails.trans ?_ (sepExists_intro _ physAvail)
      refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_perm)
  refine materialize_err_in outPtr 0x80 96 (by decide) rfl (by sep_frame; exact Entails.rfl)
    fun bs23 tail h23 htail => ?_
  conv in regsOwn _ => rw [regs_with_sp_x19_x0 hsp_ec hx19_ec hx0_ec]
  cases hauth : pb.auth with
  | none =>
    refine open_optProtoAuth_none_in m.Block (pbPtr + 0x48#64) (by sep_frame; exact Entails.rfl)
      fun authTail ha48 hatail => ?_
    sym_steps to 0x128
    refine reaches_rw_in (pack_ct1Sent_err (F := F) m.Block outPtr bs23 tail hout_bnd h23 htail)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_optProtoAuth_none (pbPtr + 0x48#64) authTail ha48 hatail)
      (by sep_frame; exact Entails.rfl) ?_
    have h78 : (pbPtr + 0x48#64) + 0x30#64 = pbPtr + 0x78#64 := by rw [BitVec.add_assoc]; rfl
    rw [← h78]
    refine reaches_merge_uninit_in (pbPtr + 0x48#64) 0x30 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine jump_join (htail_128 _ ?_ rfl rfl) (by sep_perm)
    exact csAboveX22_step hcs_ec _
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn]
    refine open_protoAuth_in m.Block (pbPtr + 0x48#64) a (by sep_frame; exact Entails.rfl) fun _ => ?_
    refine reaches_bupd_in (spqrByteVecOwn_to_dropVecSlot m (pbPtr + 0x48#64) a.rootKey)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (spqrByteVecOwn_to_dropVecSlot m ((pbPtr + 0x48#64) + 24#64) a.macKey)
      (by sep_frame; exact Entails.rfl) ?_
    refine open_dropVecSlot_in m (pbPtr + 0x48#64) (by sep_frame; exact Entails.rfl)
      fun capRk bufRk lenRk hr24 hr63 _ _ => ?_
    refine open_dropVecSlot_in m ((pbPtr + 0x48#64) + 24#64) (by sep_frame; exact Entails.rfl)
      fun capMk bufMk lenMk hm24 hm63 _ _ => ?_
    have h50 : (pbPtr + 0x48#64) + 8#64 = pbPtr + 0x50#64 := by rw [BitVec.add_assoc]; rfl
    have h58 : (pbPtr + 0x48#64) + 16#64 = pbPtr + 0x58#64 := by rw [BitVec.add_assoc]; rfl
    have h60 : (pbPtr + 0x48#64) + 24#64 = pbPtr + 0x60#64 := by rw [BitVec.add_assoc]; rfl
    have h68 : (pbPtr + 0x60#64) + 8#64 = pbPtr + 0x68#64 := by rw [BitVec.add_assoc]; rfl
    have h70 : (pbPtr + 0x60#64) + 16#64 = pbPtr + 0x70#64 := by rw [BitVec.add_assoc]; rfl
    rw [h60, h50, h58, h68, h70]; sym_steps to 0x100; sym_branch hcmn
    · exfalso; exact ofNat64_ne_nicheMinus1 hr63 ((cmn_minus1_beq_iff _).mp hcmn)
    · suffices h114 : ∀ rb_114 : MachineRegs,
          CsAboveX22 rb rb_114 → rb_114.sp = rb.sp - 0xb0#64 → rb_114.x19 = pbPtr →
          Reaches onExit (pl.atomAddr ct1SentFromPbAtom.id + 0x114#64)
            (ctx ∗ regsOwn rb_114 ∗ StackBelow (rb.sp - 0xb0#64) subSN ∗
              ptsToUninit (rb.sp - 0xb0#64) 0x80 ∗
              ptsTo ((rb.sp - 0xb0#64) + 0x80#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
              ptsTo ((rb.sp - 0xb0#64) + 0x90#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
              ptsTo ((rb.sp - 0xb0#64) + 0xa0#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
              Ct1SentResultOwn (F := F) m.Block outPtr .full (.error (.err .stateDecode)) ∗
              ptsToUninit (pbPtr + 0x48#64) 0x18 ∗
              ptsToU64 (pbPtr + 0x60#64) .full (BitVec.ofNat 64 capMk) ∗
              ptsToU64 (pbPtr + 0x68#64) .full bufMk ∗ ptsToU64 (pbPtr + 0x70#64) .full lenMk ∗
              (if capMk = 0 then emp else ptsToUninit bufMk capMk ∗ m.Block bufMk capMk) ∗
              DropVecSlot m pbPtr ∗ DropVecSlot m (pbPtr + 0x18#64) ∗ DropVecSlot m (pbPtr + 0x30#64) ∗
              ptsToUninit (pbPtr + 0x78#64) 8 ∗ m.Heap physAvail slotsAvail) postGoal by
        sym_branch hcbzR
        · have hr0 := cbz_zero_of_lt hr63 hcbzR
          subst hr0; simp only [↓reduceIte, emp_sepConj]; rw [← h50, ← h58]
          refine reaches_rw_in (pack_ct1Sent_err (F := F) m.Block outPtr bs23 tail hout_bnd h23 htail)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x48#64) 0#64 bufRk lenRk hr24)
            (by sep_frame; exact Entails.rfl) ?_
          refine jump_join (h114 _ ?_ rfl rfl) (by sep_perm)
          exact csAboveX22_step hcs_ec _
        · have hr0 := cbz_ne_zero hcbzR
          simp only [hr0, ↓reduceIte]
          have _hven110 := hpl.ven_ct1_sent 0x110 (by decide)
          sym_steps to 0x110; have hdeallocR := dealloc_no_refund_ok deps bufRk capRk physAvail slotsAvail
          sym_call hdeallocR; rw [← h50, ← h58]
          refine reaches_rw_in (pack_ct1Sent_err (F := F) m.Block outPtr bs23 tail hout_bnd h23 htail)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x48#64) (BitVec.ofNat 64 capRk) bufRk lenRk hr24)
            (by sep_frame; exact Entails.rfl) ?_
          refine jump_join (h114 _ ?_ rfl rfl) (by sep_perm)
          exact csAboveX22_after_call hcs_ec ‹_›
      intro rb_114 hcs_114 hsp_114 hx19_114
      conv in regsOwn _ => rw [regs_with_sp_x19 hsp_114 hx19_114]
      sym_steps to 0x118; sym_branch hcbzM
      · have hm0 := cbz_zero_of_lt hm63 hcbzM
        subst hm0; simp only [↓reduceIte, emp_sepConj]; rw [← h68, ← h70, ← h60]
        refine reaches_bupd_in (forget_vec_hdr24 ((pbPtr + 0x48#64) + 24#64) 0#64 bufMk lenMk hm24)
          (by sep_frame; exact Entails.rfl) ?_
        rw [h60]
        refine reaches_merge_uninit_in (pbPtr + 0x48#64) 0x18 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
        have h78 : (pbPtr + 0x48#64) + 0x30#64 = pbPtr + 0x78#64 := by rw [BitVec.add_assoc]; rfl
        rw [← h78]
        refine reaches_merge_uninit_in (pbPtr + 0x48#64) 0x30 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine jump_join (htail_128 _ ?_ rfl rfl) (by sep_perm)
        exact csAboveX22_step hcs_114 _
      · have hm0 := cbz_ne_zero hcbzM
        simp only [hm0, ↓reduceIte]
        have _hven124 := hpl.ven_ct1_sent 0x124 (by decide)
        sym_steps to 0x124; have hdeallocM := dealloc_no_refund_ok deps bufMk capMk physAvail slotsAvail
        sym_call hdeallocM; rw [← h68, ← h70, ← h60]
        refine reaches_bupd_in (forget_vec_hdr24 ((pbPtr + 0x48#64) + 24#64) (BitVec.ofNat 64 capMk) bufMk lenMk hm24)
          (by sep_frame; exact Entails.rfl) ?_
        rw [h60]
        refine reaches_merge_uninit_in (pbPtr + 0x48#64) 0x18 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
        have h78 : (pbPtr + 0x48#64) + 0x30#64 = pbPtr + 0x78#64 := by rw [BitVec.add_assoc]; rfl
        rw [← h78]
        refine reaches_merge_uninit_in (pbPtr + 0x48#64) 0x30 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine jump_join (htail_128 _ ?_ rfl rfl) (by sep_perm)
        exact csAboveX22_after_call hcs_114 ‹_›

set_option maxHeartbeats 400000 in
theorem ct1_sent_from_pb_atom_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (outPtr pbPtr : BitVec 64) (pb : V1State.Unchunked.Ct1Sent)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
    (hmax : OptAuthMaxOk pb.auth ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hphys_ge : ct1SentFromPbPhysNeed deps pb ≤ physNeed := by omega)
    (hslots_ge : ct1SentFromPbSlotsNeed deps pb ≤ slotsNeed := by omega)
    (hstack_ge : ct1SentFromPbStackNeed deps ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr ct1SentFromPbAtom.id) ctx
      (ct1SentFromPbSpec F m.Heap m.Block outPtr pbPtr pb
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq
    (spec := ct1SentFromPbSpec F m.Heap m.Block outPtr pbPtr pb
      physAvail slotsAvail (ct1SentFromPbPhysNeed deps pb)
      (ct1SentFromPbSlotsNeed deps pb) (ct1SentFromPbStackNeed deps))
    hstack_ge
    (fun rb => by
      dsimp only [ct1SentFromPbSpec]
      apply pure_sepConj_elim_left; intro ⟨h0, h1, h2, h3, hp, hs⟩
      exact pure_sepConj_intro_left ⟨h0, h1, h2, h3, by omega, by omega⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [ct1SentFromPbSpec]
      apply sepExists_elim; intro pa; apply sepExists_elim; intro sa
      apply pure_sepConj_elim_left; intro ⟨hp, hs⟩
      refine Entails.trans ?_ (sepExists_intro _ pa)
      refine Entails.trans ?_ (sepExists_intro _ sa)
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl)
    ?_
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [ct1SentFromPbSpec, ct1SentFromPbStackNeed]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hout_bnd, hpb_bnd, hpa, hsa⟩ => ?_
  subst hx0 hx1
  set outPtr := rb.x0; set pbPtr := rb.x1
  let subSN := max (max deps.authStackNeed deps.deallocSN) deps.dropPbCt1EkSN
  have hsn_auth : deps.authStackNeed ≤ subSN := by dsimp [subSN]; omega
  have hsn_dealloc : deps.deallocSN ≤ subSN := by dsimp [subSN]; omega
  have hsn_drop : deps.dropPbCt1EkSN ≤ subSN := by dsimp [subSN]; omega
  sym_open_inv [UnchunkedCt1SentPBOwn]
  refine open_byteVec_in m pbPtr pb.hdr (by sep_frame; exact Entails.rfl)
    fun capH bufH hh24 hh_le hh_cap63 hh_ne hh_bnd => ?_
  refine open_byteVec_in m (pbPtr + 0x18#64) pb.es (by sep_frame; exact Entails.rfl)
    fun capE bufE he24 he_le he_cap63 he_ne he_bnd => ?_
  refine open_byteVec_in m (pbPtr + 0x30#64) pb.ct1 (by sep_frame; exact Entails.rfl)
    fun capC bufC hc24 hc_le hc_cap63 hc_ne hc_bnd => ?_
  have he20 : (pbPtr + 0x18#64) + 8#64 = pbPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  have he28 : (pbPtr + 0x18#64) + 16#64 = pbPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  have hc38 : (pbPtr + 0x30#64) + 8#64 = pbPtr + 0x38#64 := by rw [BitVec.add_assoc]; rfl
  have hc40 : (pbPtr + 0x30#64) + 16#64 = pbPtr + 0x40#64 := by rw [BitVec.add_assoc]; rfl
  rw [he20, he28, hc38, hc40]
  sym_stack_alloc 0xb0
  have hspB0 : 0xb0 ≤ rb.sp.toNat := by assumption
  have hsp_al : (rb.sp - 0xb0#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hspB0)]
    change (rb.sp.toNat - 0xb0) % 16 = 0; omega
  set postGoal : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (0xb0 + subSN) ∗
      (∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - ct1SentFromPbPhysNeed deps pb ≤ physAfter ∧
          slotsAvail - ct1SentFromPbSlotsNeed deps pb ≤ slotsAfter⌝ ∗
        Ct1SentResultOwn (F := F) m.Block outPtr .full (Ct1Sent.from_pb (spqrAuthApi F) pb) ∗
        ptsToUninit pbPtr 0x80 ∗ m.Heap physAfter slotsAfter)
  have to_err_ec : ∀ (rb_br : MachineRegs)
      (herr_eq : Ct1Sent.from_pb (spqrAuthApi F) pb = .error (.err .stateDecode)),
      CsAboveX22 rb rb_br → rb_br.sp = rb.sp - 0xb0#64 → rb_br.x19 = pbPtr → rb_br.x0 = outPtr →
      Reaches onExit (pl.atomAddr ct1SentFromPbAtom.id + 0xec#64)
        (ctx ∗ regsOwn rb_br ∗ StackBelow (rb.sp - 0xb0#64) subSN ∗
          ptsToUninit (rb.sp - 0xb0#64) 0x80 ∗
          ptsTo ((rb.sp - 0xb0#64) + 0x80#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
          ptsTo ((rb.sp - 0xb0#64) + 0x90#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
          ptsTo ((rb.sp - 0xb0#64) + 0xa0#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
          ptsToUninit outPtr 0x80 ∗
          ptsToU64 pbPtr .full (BitVec.ofNat 64 capH) ∗ ptsToU64 (pbPtr + 8#64) .full bufH ∗
          ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.hdr.length) ∗
          (if capH = 0 then emp else ptsTo bufH .full pb.hdr ∗
            ptsToUninit (bufH + BitVec.ofNat 64 pb.hdr.length) (capH - pb.hdr.length) ∗ m.Block bufH capH) ∗
          ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 capE) ∗ ptsToU64 (pbPtr + 0x20#64) .full bufE ∗
          ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.es.length) ∗
          (if capE = 0 then emp else ptsTo bufE .full pb.es ∗
            ptsToUninit (bufE + BitVec.ofNat 64 pb.es.length) (capE - pb.es.length) ∗ m.Block bufE capE) ∗
          ptsToU64 (pbPtr + 0x30#64) .full (BitVec.ofNat 64 capC) ∗ ptsToU64 (pbPtr + 0x38#64) .full bufC ∗
          ptsToU64 (pbPtr + 0x40#64) .full (BitVec.ofNat 64 pb.ct1.length) ∗
          (if capC = 0 then emp else ptsTo bufC .full pb.ct1 ∗
            ptsToUninit (bufC + BitVec.ofNat 64 pb.ct1.length) (capC - pb.ct1.length) ∗ m.Block bufC capC) ∗
          OptProtoAuthenticatorOwn m.Block (pbPtr + 0x48#64) .full pb.auth ∗
          ptsToU64 (pbPtr + 0x78#64) .full pb.epoch ∗ m.Heap physAvail slotsAvail) postGoal := by
    intro rb_br herr_eq hcs_br hsp_br hx19_br hx0_br
    rw [← he20, ← he28, ← hc38, ← hc40]
    refine reaches_bupd_in (pack_dropVecSlot_raw m pbPtr pb.hdr capH bufH hh24 hh_le hh_cap63 hh_ne hh_bnd) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (pack_dropVecSlot_raw m (pbPtr + 0x18#64) pb.es capE bufE he24 he_le he_cap63 he_ne he_bnd) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (pack_dropVecSlot_raw m (pbPtr + 0x30#64) pb.ct1 capC bufC hc24 hc_le hc_cap63 hc_ne hc_bnd) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 (pbPtr + 0x78#64) pb.epoch) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (ct1Sent_err_ec m deps rb rb_br outPtr pbPtr pb physAvail slotsAvail hpl hcode hsp hspB0 hout_bnd hpb_bnd herr_eq hcs_br hsp_br hx19_br hx0_br) (by sep_perm)
  sym_steps to 0x20; simp only [Nat.add_sub_cancel_left, BitVec.add_assoc]; sym_branch hne_hdr
  · have hhdr_ne_sz : pb.hdr.length ≠ HEADER_SIZE := cmp_bne_ne hne_hdr
    have herr_eq : Ct1Sent.from_pb (spqrAuthApi F) pb = .error (.err .stateDecode) := by unfold Ct1Sent.from_pb; simp [hhdr_ne_sz]
    refine jump_join (to_err_ec _ herr_eq ?_ rfl rfl rfl) (by sep_perm); exact csAboveX22_step (rb := rb) {} _
  · have hhdr_eq_sz : pb.hdr.length = HEADER_SIZE := cmp_bne_eq_of_lt (by omega) (by decide) hne_hdr
    sym_steps to 0x2c; sym_branch hne_es
    · have hes_ne_sz : pb.es.length ≠ ENCAPSULATION_STATE_SIZE := cmp_bne_ne hne_es
      have herr_eq : Ct1Sent.from_pb (spqrAuthApi F) pb = .error (.err .stateDecode) := by unfold Ct1Sent.from_pb; simp [hhdr_eq_sz, hes_ne_sz]
      refine jump_join (to_err_ec _ herr_eq ?_ rfl rfl rfl) (by sep_perm); exact csAboveX22_step (rb := rb) {} _
    · have hes_eq_sz : pb.es.length = ENCAPSULATION_STATE_SIZE := cmp_bne_eq_of_lt (by omega) (by decide) hne_es
      sym_steps to 0x38; sym_branch hne_ct1
      · have hct1_ne_sz : pb.ct1.length ≠ CIPHERTEXT1_SIZE := cmp_bne_ne hne_ct1
        have herr_eq : Ct1Sent.from_pb (spqrAuthApi F) pb = .error (.err .stateDecode) := by unfold Ct1Sent.from_pb; simp [hhdr_eq_sz, hes_eq_sz, hct1_ne_sz]
        refine jump_join (to_err_ec _ herr_eq ?_ rfl rfl rfl) (by sep_perm); exact csAboveX22_step (rb := rb) {} _
      · have hct1_eq_sz : pb.ct1.length = CIPHERTEXT1_SIZE := cmp_bne_eq_of_lt (by omega) (by decide) hne_ct1
        cases hauth : pb.auth with
        | none =>
          have herr_eq : Ct1Sent.from_pb (spqrAuthApi F) pb = .error (.err .stateDecode) := by unfold Ct1Sent.from_pb; simp [hhdr_eq_sz, hes_eq_sz, hct1_eq_sz, hauth]
          refine open_optProtoAuth_none_in m.Block (pbPtr + 0x48#64) (by sep_frame; exact Entails.rfl) fun authTail ha48 hatail => ?_
          refine materialize_err_in outPtr 0x80 96 (by decide) rfl (by sep_frame; exact Entails.rfl) fun bs23 tail h23 htail => ?_
          have _hven1ac := hpl.ven_ct1_sent 0x1ac (by decide)
          sym_steps to 0x1ac; rw [← he20, ← he28, ← hc38, ← hc40]
          refine reaches_rw_in (pack_ct1Sent_err (F := F) m.Block outPtr bs23 tail hout_bnd h23 htail) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_rw_in (pack_byteVec_hdr m pbPtr pb.hdr capH bufH hh24 hh_le hh_cap63 hh_ne hh_bnd) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_rw_in (pack_byteVec_hdr m (pbPtr + 0x18#64) pb.es capE bufE he24 he_le he_cap63 he_ne he_bnd) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_rw_in (pack_byteVec_hdr m (pbPtr + 0x30#64) pb.ct1 capC bufC hc24 hc_le hc_cap63 hc_ne hc_bnd) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_rw_in
            (show (ptsToU64 (pbPtr + 0x48#64) .full vecNoneNicheWord ∗ ptsTo ((pbPtr + 0x48#64) + 8#64) .full authTail) ⊢
                OptProtoAuthenticatorOwn m.Block (pbPtr + 0x48#64) .full pb.auth by
              rw [hauth]; dsimp only [OptProtoAuthenticatorOwn]
              refine Entails.trans ?_ (sepExists_intro _ authTail)
              exact pure_sepConj_intro_left ⟨ha48, hatail⟩ Entails.rfl)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_rw_in
            (show (SpqrByteVecOwn m.Block pbPtr .full pb.hdr ∗ SpqrByteVecOwn m.Block (pbPtr + 0x18#64) .full pb.es ∗
                SpqrByteVecOwn m.Block (pbPtr + 0x30#64) .full pb.ct1 ∗ OptProtoAuthenticatorOwn m.Block (pbPtr + 0x48#64) .full pb.auth ∗
                ptsToU64 (pbPtr + 0x78#64) .full pb.epoch) ⊢
              UnchunkedCt1SentEkReceivedPBOwn m.Block pbPtr .full { epoch := pb.epoch, auth := pb.auth, es := pb.hdr, ek := pb.es, ct1 := pb.ct1 } by
              rw [← unchunkedCt1SentPB_eq_ct1SentEkRecvPB]; exact pure_sepConj_intro_left hpb_bnd Entails.rfl)
            (by sep_frame; exact Entails.rfl) ?_
          sym_stack_free; dsimp only [postGoal, subSN, outPtr, pbPtr]; rw [herr_eq, Nat.add_comm 0xb0]
          have hdrop := deps.drop_pb_ct1_ek_ok pbPtr
            { epoch := pb.epoch, auth := pb.auth, es := pb.hdr, ek := pb.es, ct1 := pb.ct1 } physAvail slotsAvail
          sym_call hdrop; sep_cancel
          rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro pa_drop
          rw [Carbon.sepConj_assoc]; apply pure_sepConj_elim_left; intro hpa_drop
          refine Entails.trans ?_ (sepExists_intro _ pa_drop)
          refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
          exact pure_sepConj_intro_left
            ⟨by simp only [ct1SentFromPbPhysNeed, hauth]; omega,
             by simp only [ct1SentFromPbSlotsNeed, hauth]; omega⟩ (by sep_perm)
        | some a =>
          have hok_eq : Ct1Sent.from_pb (spqrAuthApi F) pb =
              .ok { epoch := pb.epoch, auth := Authenticator.fromPb a, hdr := pb.hdr, es := pb.es, ct1 := pb.ct1 } := by
            unfold Ct1Sent.from_pb spqrAuthApi; simp [hhdr_eq_sz, hes_eq_sz, hct1_eq_sz, hauth]
          dsimp only [ct1SentFromPbPhysNeed, ct1SentFromPbSlotsNeed] at hpa hsa ⊢
          simp only [hauth] at hpa hsa hmax ⊢
          obtain ⟨hr_max, hm_max⟩ := auth_keys_le_max_of_phys (Nat.le_trans (deps.auth_phys_ge a) hpa) hmax
          dsimp only [OptProtoAuthenticatorOwn]
          refine open_protoAuth_in m.Block (pbPtr + 0x48#64) a (by sep_frame; exact Entails.rfl) fun ha48 => ?_
          refine open_byteVec_in m (pbPtr + 0x48#64) a.rootKey (by sep_frame; exact Entails.rfl)
            fun capRk bufRk hr24 hr_le hrcap63 hrne hrbnd => ?_
          refine open_byteVec_in m ((pbPtr + 0x48#64) + 24#64) a.macKey (by sep_frame; exact Entails.rfl)
            fun capMk bufMk hm24 hm_le hmcap63 hmne hmbnd => ?_
          sym_steps to 0x48; sym_branch hcmn
          · exfalso; exact ofNat64_ne_nicheMinus1 hrcap63 ((cmn_minus1_beq_iff _).mp hcmn)
          · have _hven58 := hpl.ven_ct1_sent 0x58 (by decide)
            have hsp_sub_toNat : (rb.sp - 0xb0#64).toNat = rb.sp.toNat - 0xb0 := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hspB0)]; rfl
            have hsp8_bnd : ((rb.sp - 0xb0#64) + 8#64).toNat + 0x30 ≤ 2 ^ 64 := by
              have h128 : (rb.sp - 0xb0#64).toNat + 0x80 ≤ 2 ^ 64 := by have := rb.sp.isLt; omega
              exact add_ofNat_bound h128 (by decide)
            rw [ptsToUninit_add (addr := rb.sp - 0xb0#64) (m := 8) (n := 0x78) (by decide),
              ptsToUninit_add (addr := (rb.sp - 0xb0#64) + 8#64) (m := 0x30) (n := 0x48) (by decide)]
            sym_steps to 0x58
            refine reaches_rw_in (split_byteVec_half m (pbPtr + 0x48#64) a.rootKey capRk bufRk hr24 hr_le hrcap63 hrne hrbnd) (by sep_frame; exact Entails.rfl) ?_
            refine reaches_rw_in (split_byteVec_half m ((pbPtr + 0x48#64) + 24#64) a.macKey capMk bufMk hm24 hm_le hmcap63 hmne hmbnd) (by sep_frame; exact Entails.rfl) ?_
            refine reaches_rw_in
              (show (SpqrByteVecOwn m.Block (pbPtr + 0x48#64) dqHalf a.rootKey ∗ SpqrByteVecOwn m.Block ((pbPtr + 0x48#64) + 24#64) dqHalf a.macKey) ⊢
                  ProtoAuthenticatorOwn m.Block (pbPtr + 0x48#64) dqHalf a from pure_sepConj_intro_left ha48 Entails.rfl)
              (by sep_frame; exact Entails.rfl) ?_
            have hcall_auth := deps.auth_from_pb_ok ((rb.sp - 0xb0#64) + 8#64) (pbPtr + 0x48#64) dqHalf a physAvail slotsAvail hr_max hm_max
            have hpure_auth : ((rb.sp - 0xb0#64) + 8#64).toNat + 0x30 ≤ 2 ^ 64 ∧ (pbPtr + 0x48#64).toNat + 0x30 ≤ 2 ^ 64 ∧
                deps.authPhysNeed a ≤ physAvail ∧ deps.authSlotsNeed a ≤ slotsAvail := ⟨hsp8_bnd, ha48, hpa, hsa⟩
            sym_call hcall_auth
            have hcs_call := ‹CalleeSavedPreserved _ _›
            refine open_authCall_post_in m ((rb.sp - 0xb0#64) + 8#64) (pbPtr + 0x48#64) dqHalf a
              physAvail slotsAvail (deps.authPhysNeed a) (deps.authSlotsNeed a)
              (by sep_frame; exact Entails.rfl) fun pa1 sa1 hpa1 hsa1 => ?_
            refine open_auth_in m.Block ((rb.sp - 0xb0#64) + 8#64) (Authenticator.fromPb a) (by sep_frame; exact Entails.rfl) fun _ => ?_
            refine open_byteVec_in m ((rb.sp - 0xb0#64) + 8#64) (Authenticator.fromPb a).rootKey (by sep_frame; exact Entails.rfl)
              fun capOrk bufOrk hork24 hork_le hork63 hork_ne hork_bnd => ?_
            refine open_byteVec_in m (((rb.sp - 0xb0#64) + 8#64) + 24#64) (Authenticator.fromPb a).macKey (by sep_frame; exact Entails.rfl)
              fun capOmk bufOmk homk24 homk_le homk63 homk_ne homk_bnd => ?_
            refine reaches_rw_in
              (show ProtoAuthenticatorOwn m.Block (pbPtr + 0x48#64) dqHalf a ⊢
                  SpqrByteVecOwn m.Block (pbPtr + 0x48#64) dqHalf a.rootKey ∗ SpqrByteVecOwn m.Block ((pbPtr + 0x48#64) + 24#64) dqHalf a.macKey from
                pure_sepConj_elim_left fun _ => Entails.rfl)
              (by sep_frame; exact Entails.rfl) ?_
            refine reaches_bupd_in (rejoin_byteVec_half_reclaim m (pbPtr + 0x48#64) a.rootKey capRk bufRk hr_le hrcap63 hrbnd) (by sep_frame; exact Entails.rfl) ?_
            refine reaches_bupd_in (rejoin_byteVec_half_reclaim m ((pbPtr + 0x48#64) + 24#64) a.macKey capMk bufMk hm_le hmcap63 hmbnd) (by sep_frame; exact Entails.rfl) ?_
            refine reaches_bupd_in (forget_u64 (pbPtr + 0x78#64) pb.epoch) (by sep_frame; exact Entails.rfl) ?_
            have hsp10 : ((rb.sp - 0xb0#64) + 8#64) + 8#64 = (rb.sp - 0xb0#64) + 0x10#64 := by rw [BitVec.add_assoc]; rfl
            have hsp18 : ((rb.sp - 0xb0#64) + 8#64) + 16#64 = (rb.sp - 0xb0#64) + 0x18#64 := by rw [BitVec.add_assoc]; rfl
            have hsp20 : ((rb.sp - 0xb0#64) + 8#64) + 24#64 = (rb.sp - 0xb0#64) + 0x20#64 := by rw [BitVec.add_assoc]; rfl
            have hsp28 : ((rb.sp - 0xb0#64) + 0x20#64) + 8#64 = (rb.sp - 0xb0#64) + 0x28#64 := by rw [BitVec.add_assoc]; rfl
            have hsp30 : ((rb.sp - 0xb0#64) + 0x20#64) + 16#64 = (rb.sp - 0xb0#64) + 0x30#64 := by rw [BitVec.add_assoc]; rfl
            have hsp38 : ((rb.sp - 0xb0#64) + 8#64) + 0x30#64 = (rb.sp - 0xb0#64) + 0x38#64 := by rw [BitVec.add_assoc]; rfl
            have hpb50 : (pbPtr + 0x48#64) + 8#64 = pbPtr + 0x50#64 := by rw [BitVec.add_assoc]; rfl
            have hpb58 : (pbPtr + 0x48#64) + 16#64 = pbPtr + 0x58#64 := by rw [BitVec.add_assoc]; rfl
            have hpb60 : (pbPtr + 0x48#64) + 24#64 = pbPtr + 0x60#64 := by rw [BitVec.add_assoc]; rfl
            have hpb68 : (pbPtr + 0x60#64) + 8#64 = pbPtr + 0x68#64 := by rw [BitVec.add_assoc]; rfl
            have hpb70 : (pbPtr + 0x60#64) + 16#64 = pbPtr + 0x70#64 := by rw [BitVec.add_assoc]; rfl
            rw [hsp20, hsp10, hsp18, hsp28, hsp30, hsp38, hpb60, hpb50, hpb58, hpb68, hpb70]
            sym_steps to 0x94
            dsimp only [outPtr, pbPtr]
            simp only [split_ptsTo256, split_ptsTo128, BitVec.add_assoc]
            sym_steps to 0xb4
            simp only [split_ptsTo256, split_ptsTo128, split_ptsTo64_pair, BitVec.add_assoc]
            refine reaches_rw_in
              (pack_auth_hdrs m outPtr (Authenticator.fromPb a) capOrk bufOrk capOmk bufOmk
                (by omega) hork_le hork63 hork_ne hork_bnd homk_le homk63 homk_ne homk_bnd)
              (by sep_frame; exact Entails.rfl) ?_
            refine reaches_rw_in
              (by
                have hp := pack_byteVec_hdr m (outPtr + 0x30#64) pb.hdr capH bufH
                  (add_ofNat_bound hout_bnd (by decide)) hh_le hh_cap63 hh_ne hh_bnd
                simpa only [BitVec.add_assoc] using hp)
              (by sep_frame; exact Entails.rfl) ?_
            refine reaches_rw_in
              (by
                have hp := pack_byteVec_hdr m (outPtr + 0x48#64) pb.es capE bufE
                  (add_ofNat_bound hout_bnd (by decide)) he_le he_cap63 he_ne he_bnd
                simpa only [BitVec.add_assoc] using hp)
              (by sep_frame; exact Entails.rfl) ?_
            refine reaches_rw_in
              (by
                have hp := pack_byteVec_hdr m (outPtr + 0x60#64) pb.ct1 capC bufC
                  (add_ofNat_bound hout_bnd (by decide)) hc_le hc_cap63 hc_ne hc_bnd
                simpa only [BitVec.add_assoc] using hp)
              (by sep_frame; exact Entails.rfl) ?_
            refine reaches_rw_in
              (show (AuthenticatorOwn m.Block outPtr .full (Authenticator.fromPb a) ∗
                  SpqrByteVecOwn m.Block (outPtr + 0x30#64) .full pb.hdr ∗
                  SpqrByteVecOwn m.Block (outPtr + 0x48#64) .full pb.es ∗
                  SpqrByteVecOwn m.Block (outPtr + 0x60#64) .full pb.ct1 ∗
                  ptsToU64 (outPtr + 0x78#64) .full pb.epoch) ⊢
                Ct1SentResultOwn (F := F) m.Block outPtr .full
                  (.ok { epoch := pb.epoch, auth := Authenticator.fromPb a, hdr := pb.hdr, es := pb.es, ct1 := pb.ct1 }) from
                pure_sepConj_intro_left hout_bnd Entails.rfl)
              (by sep_frame; exact Entails.rfl) ?_
            have hf_ork := forget_vec_hdr24 ((rb.sp - 0xb0#64) + 8#64) (BitVec.ofNat 64 capOrk) bufOrk
              (BitVec.ofNat 64 (Authenticator.fromPb a).rootKey.length) hork24
            have hf_omk := forget_vec_hdr24 (((rb.sp - 0xb0#64) + 8#64) + 24#64) (BitVec.ofNat 64 capOmk) bufOmk
              (BitVec.ofNat 64 (Authenticator.fromPb a).macKey.length) homk24
            have hf_hdr := forget_vec_hdr24 pbPtr (BitVec.ofNat 64 capH) bufH (BitVec.ofNat 64 pb.hdr.length) hh24
            have hf_es := forget_vec_hdr24 (pbPtr + 0x18#64) (BitVec.ofNat 64 capE) bufE (BitVec.ofNat 64 pb.es.length) he24
            have hf_ct1 := forget_vec_hdr24 (pbPtr + 0x30#64) (BitVec.ofNat 64 capC) bufC (BitVec.ofNat 64 pb.ct1.length) hc24
            simp only [BitVec.add_assoc] at hf_ork hf_omk hf_es hf_ct1
            refine reaches_bupd_in hf_ork (by sep_frame; exact Entails.rfl) ?_
            refine reaches_bupd_in hf_omk (by sep_frame; exact Entails.rfl) ?_
            refine reaches_merge_uninit_in (rb.sp - 0xb0#64) 8 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
            refine reaches_merge_uninit_in (rb.sp - 0xb0#64) 32 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
            refine forget_merge_u64_in (rb.sp - 0xb0#64) 56 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
            refine forget_merge_u64_in (rb.sp - 0xb0#64) 64 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
            refine forget_merge_u64_in (rb.sp - 0xb0#64) 72 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
            refine forget_merge_u64_in (rb.sp - 0xb0#64) 80 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
            refine forget_merge_u64_in (rb.sp - 0xb0#64) 88 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
            refine forget_merge_u64_in (rb.sp - 0xb0#64) 96 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
            refine forget_merge_u64_in (rb.sp - 0xb0#64) 104 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
            refine forget_merge_u64_in (rb.sp - 0xb0#64) 112 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
            refine forget_merge_u64_in (rb.sp - 0xb0#64) 120 _ (by decide) (by sep_frame; exact Entails.rfl) ?_
            refine reaches_bupd_in hf_hdr (by sep_frame; exact Entails.rfl) ?_
            refine reaches_bupd_in hf_es (by sep_frame; exact Entails.rfl) ?_
            refine reaches_bupd_in hf_ct1 (by sep_frame; exact Entails.rfl) ?_
            refine reaches_merge_uninit_in pbPtr 0x18 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
            refine reaches_merge_uninit_in pbPtr 0x30 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
            suffices hc8 : ∀ rb_c8 : MachineRegs,
                CsAboveX22 rb rb_c8 → rb_c8.sp = rb.sp - 0xb0#64 → rb_c8.x19 = pbPtr →
                Reaches onExit (pl.atomAddr ct1SentFromPbAtom.id + 0xc8#64)
                  (ctx ∗ regsOwn rb_c8 ∗ StackBelow (rb.sp - 0xb0#64) subSN ∗
                    ptsToUninit pbPtr 0x60 ∗
                    ptsToUninit (rb.sp - 0xb0#64) 0x80 ∗
                    ptsToU64 ((rb.sp - 0xb0#64) + 0x80#64) .full rb.x29 ∗
                    ptsToU64 ((rb.sp - 0xb0#64) + 0x88#64) .full rb.x30 ∗
                    ptsToU64 ((rb.sp - 0xb0#64) + 0x90#64) .full rb.x22 ∗
                    ptsToU64 ((rb.sp - 0xb0#64) + 0x98#64) .full rb.x21 ∗
                    ptsToU64 ((rb.sp - 0xb0#64) + 0xa0#64) .full rb.x20 ∗
                    ptsToU64 ((rb.sp - 0xb0#64) + 0xa8#64) .full rb.x19 ∗
                    Ct1SentResultOwn (F := F) m.Block outPtr .full
                      (.ok { epoch := pb.epoch, auth := Authenticator.fromPb a, hdr := pb.hdr, es := pb.es, ct1 := pb.ct1 }) ∗
                    ptsToU64 (pbPtr + 0x60#64) .full (BitVec.ofNat 64 capMk) ∗
                    ptsToU64 (pbPtr + 0x68#64) .full bufMk ∗
                    ptsToU64 (pbPtr + 0x70#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
                    (if capMk = 0 then emp else ptsToUninit bufMk capMk ∗ m.Block bufMk capMk) ∗
                    ptsToUninit (pbPtr + 0x78#64) 8 ∗ m.Heap pa1 sa1) postGoal by
              sym_branch hcbzRk
              · have hr0 := cbz_zero_of_lt hrcap63 hcbzRk
                subst hr0; simp only [↓reduceIte, emp_sepConj]; rw [← hpb50, ← hpb58]
                refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x48#64) 0#64 bufRk _ hr24)
                  (by sep_frame; exact Entails.rfl) ?_
                refine reaches_merge_uninit_in pbPtr 0x48 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
                refine jump_join (hc8 _ ?_ rfl rfl) (by sep_perm)
                exact csAboveX22_after_call (rb := rb) {} hcs_call
              · have hr0 := cbz_ne_zero hcbzRk
                simp only [hr0, ↓reduceIte]
                have _hvenc4 := hpl.ven_ct1_sent 0xc4 (by decide)
                sym_steps to 0xc4; have hdeallocRk := dealloc_no_refund_ok deps bufRk capRk pa1 sa1
                sym_call hdeallocRk; rw [← hpb50, ← hpb58]
                refine reaches_bupd_in (forget_vec_hdr24 (pbPtr + 0x48#64) (BitVec.ofNat 64 capRk) bufRk _ hr24)
                  (by sep_frame; exact Entails.rfl) ?_
                refine reaches_merge_uninit_in pbPtr 0x48 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
                refine jump_join (hc8 _ ?_ rfl rfl) (by sep_perm)
                have hcs2 := ‹CalleeSavedPreserved _ _›
                exact {
                  x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl
                  d8_eq := hcs2.d8_eq.trans hcs_call.d8_eq, d9_eq := hcs2.d9_eq.trans hcs_call.d9_eq
                  d10_eq := hcs2.d10_eq.trans hcs_call.d10_eq, d11_eq := hcs2.d11_eq.trans hcs_call.d11_eq
                  d12_eq := hcs2.d12_eq.trans hcs_call.d12_eq, d13_eq := hcs2.d13_eq.trans hcs_call.d13_eq
                  d14_eq := hcs2.d14_eq.trans hcs_call.d14_eq, d15_eq := hcs2.d15_eq.trans hcs_call.d15_eq }
            intro rb_c8 hcs_c8 hsp_c8 hx19_c8
            unfold CsAboveX22 at hcs_c8
            conv in regsOwn _ => rw [regs_with_sp_x19 hsp_c8 hx19_c8]
            sym_steps to 0xcc; sym_branch hcbzMk
            · have hm0 := cbz_zero_of_lt hmcap63 hcbzMk
              subst hm0; simp only [↓reduceIte, emp_sepConj]; sym_steps to 0x184
              rw [← hpb68, ← hpb70, ← hpb60]
              refine reaches_bupd_in (forget_vec_hdr24 ((pbPtr + 0x48#64) + 24#64) 0#64 bufMk _ hm24)
                (by sep_frame; exact Entails.rfl) ?_
              rw [hpb60]
              refine reaches_merge_uninit_in pbPtr 0x60 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
              refine reaches_merge_uninit_in pbPtr 0x78 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
              sym_stack_free; dsimp only [postGoal, outPtr, pbPtr]; rw [hok_eq]; sym_ret
              refine Entails.trans ?_ (Carbon.bupd_intro _)
              refine Entails.trans ?_ (sepExists_intro _ pa1)
              refine Entails.trans ?_ (sepExists_intro _ sa1)
              exact pure_sepConj_intro_left
                ⟨by simp only [ct1SentFromPbPhysNeed, hauth]; omega,
                 by simp only [ct1SentFromPbSlotsNeed, hauth]; omega⟩ (by sep_perm)
            · have hm0 := cbz_ne_zero hcbzMk
              simp only [hm0, ↓reduceIte]
              have _hvene8 := hpl.ven_ct1_sent 0xe8 (by decide)
              sym_steps to 0xe8; rw [← hpb68, ← hpb70, ← hpb60]
              refine reaches_bupd_in (forget_vec_hdr24 ((pbPtr + 0x48#64) + 24#64) (BitVec.ofNat 64 capMk) bufMk _ hm24)
                (by sep_frame; exact Entails.rfl) ?_
              rw [hpb60]
              refine reaches_merge_uninit_in pbPtr 0x60 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
              refine reaches_merge_uninit_in pbPtr 0x78 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
              sym_stack_free; dsimp only [postGoal, subSN, outPtr, pbPtr]; rw [hok_eq, Nat.add_comm 0xb0]
              have hdeallocMk := dealloc_no_refund_ok deps bufMk capMk pa1 sa1
              sym_call hdeallocMk; sep_cancel
              refine Entails.trans ?_ (sepExists_intro _ pa1)
              refine Entails.trans ?_ (sepExists_intro _ sa1)
              exact pure_sepConj_intro_left
                ⟨by simp only [ct1SentFromPbPhysNeed, hauth]; omega,
                 by simp only [ct1SentFromPbSlotsNeed, hauth]; omega⟩ (by sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunkedCt
