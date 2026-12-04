/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoDropBase
import LibsignalBinary.Proofs.Spqr.ProtoDropPb

/-!
# `libsignal_cli_ratchet` `[ChainEpoch]`, `unchunked::Ct1Sent`, & Shared PB Helpers (`Cli.SpqrSendDropLeaf`)

Proves `0-sorry` `AbiCallOk` contracts in [LibsignalBinary](../../../README.md)
for:
1. `dropSliceChainEpochAtom` (`34i`: `drop_in_place<[spqr::chain::ChainEpoch]>`),
2. `dropUnchunkedCt1SentAtom` (`34i`: `drop_in_place<spqr::v1::unchunked::send_ct::Ct1Sent>`),
plus shared protobuf niche/nested-`Vec`/shift helpers (delegated to `Spqr.ProtoDrop*`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt
  emp_sepConj sepConj_assoc pure_intro assert_pure_left sepExists_sepConj_left
  ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.LibsignalSession (ShaCompress)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (ChainEpoch ChainParamsPB spqrAuthApi)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  dropSliceChainEpochAtom dropUnchunkedCt1SentAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecSliceOwn SpqrNestedByteVecOwn AuthenticatorOwn
  ChainEpochDirOwn ChainEpochOwn ChainEpochSliceOwn OptChainParamsPBOwn reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (UnchunkedCt1SentOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  DeallocOk freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  dropGlueFixedSpec dropSliceChainEpochFixedSpec dropSliceChainEpochEmptySpec
  DropSliceReady bvec5_to_slice merge_slot_uninit unpack_dropSlotReady5
  fold_stackSlots4 join_slot_bupd bupd_rest
  add_ofNat_bound cap_ofNat64_eq_zero_iff ofNat64_eq_one_iff ofNat64_sub_one
  callee_saved_regs_eq regs_with_sp regs_with_sp_x19_x20
  CsAboveX20 cs20_step cs20_call reaches_bind_framed
  patchCsRegs cs_patched cs_step1 cs_call0 cs_call1 join_cs reaches_join_pc
  reaches_open_byteVec reaches_forget_ptsTo reaches_merge_uninit
  reaches_forget_vecHdr24 reaches_forget_dir_shell
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-! ## 1. Shared Protobuf Callee-Saved, Niche/Nested-Vec Unpack, & Shift Helpers -/

theorem regs_with_sp_x19_to_x22 {rb : MachineRegs} {sp x19 x20 x21 x22 : BitVec 64}
    (hsp : rb.sp = sp) (hx19 : rb.x19 = x19) (hx20 : rb.x20 = x20)
    (hx21 : rb.x21 = x21) (hx22 : rb.x22 = x22) :
    rb = { rb with sp := sp, x19 := x19, x20 := x20, x21 := x21, x22 := x22 } :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.regs_with_sp_x19_x20_x21_x22 hsp hx19 hx20 hx21 hx22

theorem regs_with_sp_x19_to_x23 {rb : MachineRegs} {sp x19 x20 x21 x22 x23 : BitVec 64}
    (hsp : rb.sp = sp) (hx19 : rb.x19 = x19) (hx20 : rb.x20 = x20)
    (hx21 : rb.x21 = x21) (hx22 : rb.x22 = x22) (hx23 : rb.x23 = x23) :
    rb = { rb with sp := sp, x19 := x19, x20 := x20, x21 := x21, x22 := x22, x23 := x23 } := by
  cases rb; subst hsp hx19 hx20 hx21 hx22 hx23; rfl

@[expose] def CsAboveX22 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x29 := rb.x29, sp := rb.sp } rb

@[expose] def CsAboveX23 (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22, x23 := rb.x23,
               x29 := rb.x29, sp := rb.sp } rb

theorem cs22_step {rb0 rb1 rb2 : MachineRegs} (h1 : CsAboveX22 rb0 rb1) (h2 : CsAboveX22 rb1 rb2) :
    CsAboveX22 rb0 rb2 := LibsignalBinary.Proofs.Spqr.ProtoDropPb.cs22_step h1 h2

theorem cs22_call {rb0 rb1 rb2 : MachineRegs} (h1 : CsAboveX22 rb0 rb1)
    (h2 : CalleeSavedPreserved rb1 rb2) : CsAboveX22 rb0 rb2 :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.cs22_call h1 h2

theorem cs23_step {rb0 rb1 rb2 : MachineRegs} (h1 : CsAboveX23 rb0 rb1) (h2 : CsAboveX23 rb1 rb2) :
    CsAboveX23 rb0 rb2 := by cases h1; cases h2; constructor <;> simp_all

theorem cs23_call {rb0 rb1 rb2 : MachineRegs} (h1 : CsAboveX23 rb0 rb1)
    (h2 : CalleeSavedPreserved rb1 rb2) : CsAboveX23 rb0 rb2 := by
  cases h1; cases h2; constructor <;> simp_all

theorem reaches_open_niche {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p w : BitVec 64) {φ : Prop} (tlen : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (∃ₛ tail : List (BitVec 8), ⌜φ ∧ tail.length = tlen⌝ ∗
      ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) ∗ R)
    (hk : ∀ tail : List (BitVec 8), tail.length = tlen →
      Reaches onExit pc ((ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) ∗ R) post) :
    Reaches onExit pc P post :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.reaches_open_niche p w tlen hperm hk

theorem reaches_open_nestedVec {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (vecs : List (List (BitVec 8))) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ SpqrNestedByteVecOwn block p .full vecs ∗ Frame)
    (hk : ∀ (cap : Nat) (bufPtr : BitVec 64), vecs.length ≤ cap → cap * 24 < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat % 8 = 0 → bufPtr.toNat + cap * 24 ≤ 2 ^ 64 →
      Reaches onExit pc ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 vecs.length) ∗
        (if cap = 0 then emp else SpqrByteVecSliceOwn block bufPtr .full vecs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
          block bufPtr (cap * 24))) ∗ Frame) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [SpqrNestedByteVecOwn]
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bufPtr => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, hle, hc24, hbnz, hal, hbnd⟩ => ?_
  simp only [↓reduceIte]; exact Reaches.mono_pre (by sep_perm) (hk cap bufPtr hle hc24 hbnz hal hbnd)

theorem reaches_forget_niche_tail {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p w : BitVec 64) (sz : Nat) {tail : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) ∗ R)
    (htail : tail.length + 8 = sz) (hbnd : sz ≤ 2 ^ 64 := by decide)
    (hk : Reaches onExit pc (ptsToUninit p sz ∗ R) post) : Reaches onExit pc P post :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.reaches_forget_niche_tail p w sz hperm htail hbnd hk

theorem uninit_of_optChainParamsPb (p : BitVec 64) (opt : Option ChainParamsPB) :
    OptChainParamsPBOwn p .full opt ⊢ |==> ptsToUninit p 12 :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.uninit_of_optChainParamsPb p opt

theorem reaches_forget_chainPb_shell {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (ptr w0 w1 w2 w3 w4 w5 ep0 ep1 : BitVec 64)
    (optParams : Option ChainParamsPB) (dir : BitVec 32) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗
      ptsToU64 (ptr + 0x10#64) .full w2 ∗ ptsToU64 (ptr + 0x18#64) .full w3 ∗
      ptsToU64 (ptr + 0x18#64 + 8#64) .full w4 ∗ ptsToU64 (ptr + 0x18#64 + 16#64) .full w5 ∗
      ptsToU64 (ptr + 0x30#64) .full ep0 ∗ ptsToU64 (ptr + 0x38#64) .full ep1 ∗
      OptChainParamsPBOwn (ptr + 0x40#64) .full optParams ∗
      ptsToU32 (ptr + 0x4c#64) .full dir) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit ptr 80 ∗ R) post) : Reaches onExit pc P post :=
  LibsignalBinary.Proofs.Spqr.ProtoDropPb.reaches_forget_chainPb_shell ptr w0 w1 w2 w3 w4 w5 ep0 ep1
    optParams dir hperm hk

theorem mul24_cap_toNat {cap : Nat} (hreq : cap * 24 < 2 ^ 63) :
    (let x8_3 := BitVec.ofNat 64 cap +
        (if (ShiftType.LSL == ShiftType.LSL) = true then BitVec.ofNat 64 cap <<< 1
         else if (ShiftType.LSL == ShiftType.LSR) = true then BitVec.ofNat 64 cap >>> 1
         else if (ShiftType.LSL == ShiftType.ASR) = true then (BitVec.ofNat 64 cap).sshiftRight 1
         else (BitVec.ofNat 64 cap).rotateRight 1)
     if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide False) = true then x8_3 >>> 61
     else if (BitfieldOp.UBFM == BitfieldOp.SBFM && decide False) = true then x8_3.sshiftRight 61
     else (x8_3 <<< 3) &&& 0xfffffffffffffff8#64).toNat = cap * 24 :=
  LibsignalBinary.Proofs.Spqr.ProtoDropBase.mul24_cap_toNat hreq

theorem lsl7_sub_lsl4 {cap : Nat} (h : cap * 112 < 2 ^ 63) :
    (BitVec.ofNat 64 cap <<< 7) - (BitVec.ofNat 64 cap <<< 4) =
      BitVec.ofNat 64 (cap * 112) :=
  LibsignalBinary.Proofs.Spqr.ProtoDropBase.lsl7_sub_lsl4 h

/-! ## 2. `drop_in_place<[spqr::chain::ChainEpoch]>` (`dropSliceChainEpochAtom`, `34i`) -/

set_option hygiene false in
local macro "step_ce_vec" rbFrame:ident "," elemPtr:term "," vecVal:term ","
    cbzOff:num "," callOff:num "," nextOff:num : tactic =>
  `(tactic| (
    refine reaches_join_pc (pl.atomAddr dropSliceChainEpochAtom.id + BitVec.ofNat 64 $nextOff) $rbFrame
      (fun _hnext => by
        refine reaches_open_byteVec $elemPtr ($vecVal) (by sep_frame; exact Entails.rfl)
          fun cap_iv buf_iv hlen_iv hcap_iv hbnz_iv hbnd_iv => ?_
        sym_steps to $cbzOff; sym_branch hcbz_v
        · rcases (cap_ofNat64_eq_zero_iff hcap_iv).mp hcbz_v with rfl; simp only [ite_true]
          refine reaches_forget_vecHdr24 $elemPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
          exact join_cs (by sep_frame; try exact Entails.rfl)
            (by first | exact {} | exact cs_step1 ‹CalleeSavedPreserved $rbFrame _›) _hnext
        · have hc_ne : cap_iv ≠ 0 := fun h0 => by subst h0; simp at hcbz_v
          simp only [hc_ne, ite_false]
          refine reaches_forget_ptsTo buf_iv ($vecVal).length (by sep_frame; exact Entails.rfl) rfl ?_
          refine reaches_merge_uninit buf_iv ($vecVal).length (cap_iv - ($vecVal).length)
            (by omega) (by sep_frame; exact Entails.rfl) ?_
          rw [show ($vecVal).length + (cap_iv - ($vecVal).length) = cap_iv by omega]
          have _hv := hpl.no_veneers dropSliceChainEpochAtom.id $callOff
          sym_steps to $callOff
          sym_call (dealloc_no_refund_ok m buf_iv cap_iv physAvail slotsAvail deallocSN hdealloc)
          (try sym_steps to $nextOff)
          refine reaches_forget_vecHdr24 $elemPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
          exact join_cs (by sep_frame; try exact Entails.rfl)
            (by first | exact cs_call0 (cs_patched hcs)
                      | exact cs_call1 ‹CalleeSavedPreserved $rbFrame _› (cs_patched hcs)) _hnext)
      (fun _rbJoin _hcsJoin => ?_)
    have _hcsP : CalleeSavedPreserved $rbFrame (patchCsRegs $rbFrame _rbJoin) := cs_patched _hcsJoin
    rw [← callee_saved_regs_eq _hcsJoin]; clear _hcsJoin))

private theorem drop_ce_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded dropSliceChainEpochAtom pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) (spFrame : BitVec 64) (rb0 : MachineRegs)
    (hsp_al : spFrame.toNat % 16 = 0) :
    ∀ (e : ChainEpoch) (rest : List ChainEpoch) (elemPtr : BitVec 64) (rb : MachineRegs),
      (e :: rest).length < 2 ^ 63 → elemPtr.toNat + (e :: rest).length * 112 ≤ 2 ^ 64 →
      rb.sp = spFrame → rb.x19 = BitVec.ofNat 64 (e :: rest).length →
      rb.x20 = elemPtr + 0x38#64 → CsAboveX20 rb0 rb →
      ReachesAt onExit
        (pl.atomAddr dropSliceChainEpochAtom.id + 0x28#64)
        (pl.atomAddr dropSliceChainEpochAtom.id + 0x7c#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame deallocSN ∗
          ChainEpochOwn m.Block elemPtr .full e ∗
          ChainEpochSliceOwn m.Block (elemPtr + 0x70#64) .full rest ∗ m.Heap physAvail slotsAvail)
        (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ CsAboveX20 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame deallocSN ∗
          ptsToUninit elemPtr ((e :: rest).length * 112) ∗ m.Heap physAvail slotsAvail)
  | e, rest, elemPtr, rb, hlen, hbnd, hsp_rb, hx19, hx20, hcs0 => by
    unfold ReachesAt
    have hone : ReachesAt onExit
        (pl.atomAddr dropSliceChainEpochAtom.id + 0x28#64)
        (pl.atomAddr dropSliceChainEpochAtom.id + 0x1c#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame deallocSN ∗
          ChainEpochOwn m.Block elemPtr .full e ∗ m.Heap physAvail slotsAvail)
        (∃ₛ rb1 : MachineRegs,
          ⌜rb1.sp = spFrame ∧ rb1.x19 = BitVec.ofNat 64 (e :: rest).length ∧
            rb1.x20 = elemPtr + 0x38#64 ∧ CsAboveX20 rb0 rb1⌝ ∗
          regsOwn rb1 ∗ StackBelow spFrame deallocSN ∗
          ptsToUninit elemPtr 112 ∗ m.Heap physAvail slotsAvail) := by
      unfold ReachesAt; sym_open_inv [ChainEpochOwn, ChainEpochDirOwn]
      (conv in regsOwn rb => rw [regs_with_sp_x19_x20 hsp_rb hx19 hx20]); sym_bind_regs rbFrame
      step_ce_vec rbFrame, elemPtr, e.send.next, 0x2c, 0x38, 0x3c
      step_ce_vec rbFrame, (elemPtr + 0x18#64), e.send.prev.data, 0x40, 0x4c, 0x50
      refine reaches_forget_dir_shell elemPtr e.send.ctr (by sep_frame; exact Entails.rfl) ‹pad.length = 4› ?_
      step_ce_vec rbFrame, (elemPtr + 0x38#64), e.recv.next, 0x54, 0x60, 0x64
      step_ce_vec rbFrame, ((elemPtr + 0x38#64) + 0x18#64), e.recv.prev.data, 0x68, 0x74, 0x1c
      refine reaches_forget_dir_shell (elemPtr + 0x38#64) e.recv.ctr
        (by sep_frame; exact Entails.rfl) ‹pad_1.length = 4› ?_
      refine reaches_merge_uninit elemPtr 56 56 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbCur; sym_pack_post [rbCur]
      exact cs20_step (cs20_call (cs20_step hcs0 {}) ‹CalleeSavedPreserved rbFrame _›) {}
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hone ?_
    sym_open_inv as ⟨rb1, hsp1, hx19_1, hx20_1, hcs1⟩
    (conv in regsOwn rb1 => rw [regs_with_sp_x19_x20 hsp1 hx19_1 hx20_1])
    cases rest with
    | nil =>
      sym_steps to 0x7c; simp only [ChainEpochSliceOwn, List.length_singleton, Nat.one_mul]
      sym_bind_regs rbCur; sym_pack_post [rbCur]; exact cs20_step hcs1 {}
    | cons e2 rest2 =>
      sym_steps to 0x24; sym_branch hbeq
      · exfalso; simp only [List.length_cons] at hlen hbeq
        have := (ofNat64_eq_one_iff (by omega)).mp hbeq; omega
      · dsimp only [ChainEpochSliceOwn]
        have hsub := ofNat64_sub_one (n := (e :: e2 :: rest2).length) (by simp) (by omega)
        sym_bind_regs rbNext
        have hnext20 : rbNext.x20 = (elemPtr + 0x70#64) + 0x38#64 := by
          change elemPtr + 168#64 = (elemPtr + 112#64) + 56#64; rw [BitVec.add_assoc]; rfl
        have hih := drop_ce_loop m physAvail slotsAvail deallocSN hpl hcode hdealloc
          spFrame rb0 hsp_al e2 rest2 (elemPtr + 0x70#64) rbNext
          (by simp only [List.length_cons] at hlen ⊢; omega)
          (add_ofNat_bound (a := 112) (b := (e2 :: rest2).length * 112)
            (by simp only [List.length_cons] at hbnd ⊢; omega))
          rfl (by simpa [List.length_cons] using hsub) hnext20 (cs20_step hcs1 {})
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hih ?_
        sym_open_inv as ⟨rb', hsp_rb', hcs'⟩
        refine reaches_merge_uninit elemPtr 112 ((e2 :: rest2).length * 112)
          (by simp only [List.length_cons] at hbnd ⊢; omega) (by sep_frame; exact Entails.rfl) ?_
        rw [show 112 + (e2 :: rest2).length * 112 = (e :: e2 :: rest2).length * 112 by
          simp only [List.length_cons]; omega]
        sym_pack_post [rb']

/-- Fixed-budget `AbiCallOk` contract for `drop_glue<[spqr::chain::ChainEpoch]>`. -/
theorem drop_slice_chain_epoch_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (basePtr : BitVec 64) (es : List ChainEpoch)
    (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropSliceChainEpochAtom.id) ctx
      (dropSliceChainEpochFixedSpec m.Heap m.Block basePtr es physAvail slotsAvail (32 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropSliceChainEpochAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [dropSliceChainEpochFixedSpec]
  sym_open_inv as ⟨hx0, hx1, hlen, hbnd⟩; subst hx0
  cases es with
  | nil =>
    have hrb0 : rb0 = { rb0 with x1 := 0#64 } := by cases rb0; simpa using hx1
    simp only [ChainEpochSliceOwn, List.length_nil, Nat.zero_mul, ptsToUninit_zero]
    (conv in regsOwn rb0 => rw [hrb0]); sym_steps; sym_ret
  | cons e rest =>
    have hrb0 : rb0 = { rb0 with x1 := BitVec.ofNat 64 (e :: rest).length } := by
      cases rb0; subst hx1; rfl
    dsimp only [ChainEpochSliceOwn]; (conv in regsOwn rb0 => rw [hrb0]); sym_branch hcbz
    · exfalso; simp only [List.length_cons] at hlen hcbz
      have := (cap_ofNat64_eq_zero_iff (by omega)).mp hcbz; omega
    · sym_stack_alloc 32; sym_steps to 0x28
      have hsp_al : (rb0.sp - 32#64).toNat % 16 = 0 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 32 ≤ rb0.sp.toNat; omega)]
        change (rb0.sp.toNat - 32) % 16 = 0; omega
      sym_bind_regs rbEntry
      have hloop := drop_ce_loop m physAvail slotsAvail deallocSN hpl hcode hdealloc
        (rb0.sp - 32#64) rb0 hsp_al e rest rb0.x0 rbEntry hlen hbnd rfl rfl rfl {}
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hloop ?_
      sym_open_inv as ⟨rb', hsp_rb', hcs'⟩; unfold CsAboveX20 at hcs'
      (conv in regsOwn rb' => rw [regs_with_sp hsp_rb']); sym_steps to 0x84; sym_stack_free; sym_ret

/-- Zero-length fast-path `AbiCallOk` contract for `drop_glue<[spqr::chain::ChainEpoch]>`. -/
theorem drop_slice_chain_epoch_empty_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (basePtr : BitVec 64) (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropSliceChainEpochAtom.id) ctx
      (dropSliceChainEpochEmptySpec m.Heap basePtr physAvail slotsAvail (32 + deallocSN)) := by
  refine AbiCallOk.conseq
    (spec := dropSliceChainEpochFixedSpec m.Heap m.Block basePtr [] physAvail slotsAvail (32 + deallocSN))
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
    (drop_slice_chain_epoch_fixed_ok m basePtr [] physAvail slotsAvail deallocSN hpl hctx hdealloc)
  · dsimp only [dropSliceChainEpochEmptySpec, dropSliceChainEpochFixedSpec, ChainEpochSliceOwn]
    sym_open_inv as ⟨hx0, hx1⟩; rw [emp_sepConj]
    exact assert_pure_left (pure_intro ⟨hx0, hx1, by decide, by simpa using Nat.le_of_lt basePtr.isLt⟩)
  · dsimp only [dropSliceChainEpochEmptySpec, dropSliceChainEpochFixedSpec]
    simp only [List.length_nil, Nat.zero_mul, ptsToUninit_zero, emp_sepConj]; exact Entails.rfl

/-! ## 3. `drop_in_place<unchunked::send_ct::Ct1Sent>` (`dropUnchunkedCt1SentAtom`, `34i`) -/

set_option hygiene false in
local macro "prove_cs" : tactic =>
  `(tactic| (
    repeat (cases ‹CalleeSavedPreserved _ _›)
    constructor <;> first | rfl | (try dsimp only [rb_frame] at *; simp only [*])))

set_option hygiene false in
local macro "step_uc_slot" slotExpr:term "," doneOff:num "," nextOff:num "," remLit:num "," nextPc:num "," venOff:num : tactic =>
  `(tactic| (
    suffices hnext : ∀ rb_next : MachineRegs, CalleeSavedPreserved rb_frame rb_next →
        Reaches onExit (pl.atomAddr dropUnchunkedCt1SentAtom.id + BitVec.ofNat 64 $nextPc)
          (ctx ∗ regsOwn rb_next ∗ stackSlots ∗ ptsToUninit basePtr $nextOff ∗
            DropSliceReady m.Block 1 (basePtr + BitVec.ofNat 64 $nextOff) $remLit ∗
            (tailFixed ∗ m.Heap physAvail slotsAvail)) postGoal by
      (try (intro rb_cur hcs_cur; rw [← callee_saved_regs_eq hcs_cur]))
      refine unpack_dropSlotReady5 fun cap bufPtr lenWord _h24 hcap63 _hreq63 hne => ?_
      (try rw [show (basePtr + BitVec.ofNat 64 $doneOff) + 24#64 = basePtr + BitVec.ofNat 64 $nextOff by rw [BitVec.add_assoc]; rfl])
      sym_steps; sym_branch hcbz
      · rcases (cap_ofNat64_eq_zero_iff hcap63).mp hcbz with rfl; simp only [↓reduceIte, emp_sepConj]
        refine join_slot_bupd (by prove_cs) hnext ?_
        sep_rw [merge_slot_uninit basePtr $slotExpr 0#64 bufPtr lenWord $doneOff $nextOff (by first | rfl | simp) (by decide) (by omega)]
        sep_frame
      · have hc0 : cap ≠ 0 := by rintro rfl; simp at hcbz
        simp only [hc0, ↓reduceIte, Nat.mul_one]
        have _hv := hpl.no_veneers dropUnchunkedCt1SentAtom.id $venOff
        dsimp only [stackSlots]; sym_steps
        sym_call (dealloc_no_refund_ok m bufPtr cap physAvail slotsAvail deallocSN hdealloc)
        refine join_slot_bupd (by prove_cs) hnext ?_
        dsimp only [stackSlots]
        sep_rw [merge_slot_uninit basePtr $slotExpr (BitVec.ofNat 64 cap) bufPtr lenWord $doneOff $nextOff
          (by first | rfl | simp) (by decide) (by omega)]
        sep_frame))

/-- Fixed-budget `AbiCallOk` contract for `drop_glue<unchunked::send_ct::Ct1Sent>` (`0x80` B). -/
theorem drop_unchunked_ct1_sent_fixed_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (u : Ct1Sent (spqrAuthApi F))
    (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropUnchunkedCt1SentAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x80
        (UnchunkedCt1SentOwn m.Block ptr .full u) physAvail slotsAvail (32 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropUnchunkedCt1SentAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [dropGlueFixedSpec, UnchunkedCt1SentOwn, AuthenticatorOwn]
  refine reaches_pull_pure_4 fun hx0 => ?_; subst hx0; set basePtr := rb.x0; sym_open_inv
  have hbnd128 : basePtr.toNat + 0x80 ≤ 2 ^ 64 := by assumption
  have hsplit : ptsToUninit basePtr 0x80 = (ptsToUninit basePtr 120 ∗ ptsToUninit (basePtr + 120#64) 8) := by
    rw [show basePtr + 120#64 = basePtr + BitVec.ofNat 64 120 from rfl,
      ← ptsToUninit_add (by decide : 120 + 8 ≤ 2 ^ 64)]
  set postGoal : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp (32 + deallocSN) ∗
      (ptsToUninit basePtr 0x80 ∗ m.Heap physAvail slotsAvail)
  refine Reaches.bupd_left
    (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + deallocSN) ∗
      ptsToUninit basePtr 0 ∗ DropSliceReady m.Block 1 basePtr 5 ∗
      (ptsToUninit (basePtr + 120#64) 8 ∗ m.Heap physAvail slotsAvail))
    (by rw [ptsToUninit_zero basePtr]
        sep_rw [bvec5_to_slice m basePtr u.auth.rootKey u.auth.macKey u.hdr u.es u.ct1,
          ptsTo_uninit_of_full (basePtr + 120#64) (leBytes64 u.epoch)]; sep_frame) ?_
  sym_stack_alloc 32; sym_steps to 0x0c; rw [Nat.add_sub_cancel_left]
  let rb_frame : MachineRegs := { rb with x19 := basePtr, x29 := rb.sp - 32#64, sp := rb.sp - 32#64 }
  let stackSlots : SepProp :=
    ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x19) ∗
    ptsToUninit (rb.sp - 32#64 + 16#64 + 8#64) 8 ∗ StackBelow (rb.sp - 32#64) deallocSN
  let tailFixed : SepProp := ptsToUninit (basePtr + 120#64) 8
  refine fold_stackSlots4 ?_
  change Reaches onExit _ (ctx ∗ regsOwn _ ∗ stackSlots ∗ ptsToUninit basePtr 0 ∗
    DropSliceReady m.Block 1 basePtr 5 ∗ (tailFixed ∗ m.Heap physAvail slotsAvail)) postGoal
  step_uc_slot basePtr, 0, 24, 4, 0x24, 0x20
  step_uc_slot (basePtr + BitVec.ofNat 64 24), 24, 48, 3, 0x38, 0x34
  step_uc_slot (basePtr + BitVec.ofNat 64 48), 48, 72, 2, 0x4c, 0x48
  step_uc_slot (basePtr + BitVec.ofNat 64 72), 72, 96, 1, 0x60, 0x5c
  intro rbL hcsL; rw [← callee_saved_regs_eq hcsL]
  refine unpack_dropSlotReady5 fun capL bufPtrL lenWordL _h24 hcapL _hreqL hneL => ?_
  have hd0 : DropSliceReady m.Block 1 ((basePtr + BitVec.ofNat 64 96) + 24#64) 0 = emp := rfl
  rw [hd0, emp_sepConj]; dsimp only [stackSlots]; sym_steps; sym_branch hcbzL
  · rcases (cap_ofNat64_eq_zero_iff hcapL).mp hcbzL with rfl; simp only [↓reduceIte, emp_sepConj]; sym_steps
    refine bupd_rest (stackSlots ∗ ptsToUninit basePtr 120 ∗ (tailFixed ∗ m.Heap physAvail slotsAvail))
      (by dsimp only [stackSlots]
          sep_rw [merge_slot_uninit basePtr (basePtr + BitVec.ofNat 64 96) 0#64 bufPtrL lenWordL 96 120 rfl (by decide) (by omega)]
          sep_frame) ?_
    dsimp only [stackSlots, tailFixed, postGoal]; rw [hsplit]; sym_stack_free; sym_ret
  · have hcL : capL ≠ 0 := by rintro rfl; simp at hcbzL
    simp only [hcL, ↓reduceIte, Nat.mul_one]
    have _hvL := hpl.no_veneers dropUnchunkedCt1SentAtom.id 0x78
    sym_steps to 0x78
    refine bupd_rest
      (stackSlots ∗ ptsToUninit bufPtrL capL ∗ m.Block bufPtrL capL ∗
        ptsToUninit basePtr 120 ∗ (tailFixed ∗ m.Heap physAvail slotsAvail))
      (by dsimp only [stackSlots]
          sep_rw [merge_slot_uninit basePtr (basePtr + BitVec.ofNat 64 96) (BitVec.ofNat 64 capL) bufPtrL
            lenWordL 96 120 rfl (by decide) (by omega)]
          sep_frame) ?_
    dsimp only [stackSlots, tailFixed, postGoal]; rw [hsplit]; sym_stack_free
    sym_call (dealloc_no_refund_ok m bufPtrL capL physAvail slotsAvail deallocSN hdealloc); sep_frame

end LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf
