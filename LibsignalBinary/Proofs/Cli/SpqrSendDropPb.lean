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
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf

/-!
# `libsignal_cli_ratchet` Protobuf SPQR Drop Glues (`Cli.SpqrSendDropPb`)

Proves `0-sorry` fixed-budget `AbiCallOk` contracts in [LibsignalBinary](../../../README.md)
for the 3 protobuf `CliAtoms`
`drop_glue` functions:
1. `dropOptPbCt1SentAtom` (`39i`: `drop_in_place<Option<pqrpb::v1_state::unchunked::Ct1Sent>>`),
2. `dropPbChainAtom` (`56i`: `drop_in_place<pqrpb::Chain>`),
3. `dropOptPbPolyEncoderAtom` (`57i`: `drop_in_place<Option<pqrpb::PolynomialEncoder>>`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendDropPb

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt emp_sepConj
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (
  ChainEpochPB ChainPB PolynomialEncoder V1State pbToProtoPolyEncoder
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8SliceOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  dropOptPbCt1SentAtom dropPbChainAtom dropOptPbPolyEncoderAtom
  CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  ProtoAuthenticatorOwn ProtoPolyEncoderOwn EpochDirectionPBOwn OptEpochDirectionPBOwn
  ChainEpochPBOwn ChainEpochPBSliceOwn ChainPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  OptProtoAuthenticatorOwn PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  DeallocOk freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  dropGlueFixedSpec add_ofNat_bound cap_ofNat64_eq_zero_iff ofNat64_add_k_ne_zero
  ofNat64_eq_one_iff ofNat64_sub_one callee_saved_regs_eq regs_with_sp_x19 regs_with_sp_x19_x20
  reaches_bind_framed patchCsRegs cs_patched cs_step1 cs_call0 cs_call1
  join_cs reaches_join_pc reaches_open_byteVec
  reaches_forget_ptsTo reaches_merge_uninit reaches_forget_u64 reaches_forget_vecHdr24
  reaches_forget_dir_shell
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf (
  regs_with_sp_x19_to_x22 regs_with_sp_x19_to_x23 CsAboveX22 CsAboveX23
  cs22_step cs22_call cs23_step cs23_call
  reaches_open_niche reaches_open_nestedVec reaches_forget_niche_tail
  reaches_forget_chainPb_shell mul24_cap_toNat lsl7_sub_lsl4
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-! ## 1. Shared Join & Inline `Vec<u8>` / `Option<Authenticator>` / Nested-Vec Loop Macros -/

set_option hygiene false in
local macro "close_join_nocall" rbFrame:ident "," hnext:ident : tactic =>
  `(tactic| exact join_cs (by sep_frame; try exact Entails.rfl)
    (by first | exact {} | exact cs_step1 ‹CalleeSavedPreserved $rbFrame _›) $hnext)

set_option hygiene false in
local macro "close_join_call" rbFrame:ident "," hcall:ident "," hnext:ident : tactic =>
  `(tactic| exact join_cs (by sep_frame; try exact Entails.rfl)
    (by first | exact cs_call0 (cs_patched $hcall)
              | exact cs_call1 ‹CalleeSavedPreserved $rbFrame _› (cs_patched $hcall)) $hnext)

set_option hygiene false in
local macro "join_at" callerAtom:term "," nextOff:term "," rbFrame:ident " => " stepTac:tacticSeq : tactic =>
  `(tactic| (
    refine reaches_join_pc (pl.atomAddr ($callerAtom).id + BitVec.ofNat 64 ($nextOff)) $rbFrame
      (fun _hnext => by $stepTac) (fun _rbJoin _hcsJoin => ?_)
    have _hcsP : CalleeSavedPreserved $rbFrame (patchCsRegs $rbFrame _rbJoin) := cs_patched _hcsJoin
    rw [← callee_saved_regs_eq _hcsJoin]; clear _hcsJoin))

set_option hygiene false in
local macro "open_niche" p:term "," w:term "," tlen:term : tactic =>
  `(tactic| refine reaches_open_niche $p $w $tlen (by sep_frame; exact Entails.rfl) fun _ _ => ?_)
set_option hygiene false in
local macro "forget_u64" p:term "," w:term : tactic =>
  `(tactic| refine reaches_forget_u64 $p $w (by sep_frame; exact Entails.rfl) ?_)
set_option hygiene false in
local macro "forget_pts" p:term "," n:term "," h:term : tactic =>
  `(tactic| refine reaches_forget_ptsTo $p $n (by sep_frame; exact Entails.rfl) $h ?_)
set_option hygiene false in
local macro "merge_uninit" p:term "," m:term "," n:term : tactic =>
  `(tactic| refine reaches_merge_uninit $p $m $n
    (by (try simp only [List.length_cons] at *); omega) (by sep_frame; exact Entails.rfl) ?_)
set_option hygiene false in
local macro "forget_hdr24" p:term : tactic =>
  `(tactic| refine reaches_forget_vecHdr24 $p _ _ _ (by sep_frame; exact Entails.rfl) ?_)
set_option hygiene false in
local macro "forget_niche" p:term "," w:term "," sz:term : tactic =>
  `(tactic| refine reaches_forget_niche_tail $p $w $sz (by sep_frame; exact Entails.rfl) (by omega) (by decide) ?_)
set_option hygiene false in
local macro "forget_dir_shell" p:term "," ctr:term "," hpad:term : tactic =>
  `(tactic| refine reaches_forget_dir_shell $p $ctr (by sep_frame; exact Entails.rfl) $hpad ?_)

set_option hygiene false in
local macro "step_vec_after_cap" callerAtom:term "," rbFrame:ident "," elemPtr:term "," vecVal:term ","
    capVar:ident "," bufVar:ident "," hlenVar:ident "," hcapVar:ident "," callOff:num : tactic =>
  `(tactic| join_at $callerAtom, ($callOff + 4), $rbFrame =>
    sym_branch hcbz_v
    · rcases (cap_ofNat64_eq_zero_iff $hcapVar).mp hcbz_v with rfl; simp only [ite_true]
      forget_hdr24 $elemPtr; close_join_nocall $rbFrame, _hnext
    · have hc_ne : $capVar ≠ 0 := fun h0 => by subst h0; simp at hcbz_v
      have _ := $hlenVar; simp only [hc_ne, ite_false]; forget_pts $bufVar, ($vecVal).length, rfl
      merge_uninit $bufVar, ($vecVal).length, ($capVar - ($vecVal).length)
      rw [show ($vecVal).length + ($capVar - ($vecVal).length) = $capVar by omega]
      have _hv := hpl.no_veneers ($callerAtom).id $callOff
      sym_steps to $callOff
      sym_call (dealloc_no_refund_ok m $bufVar $capVar physAvail slotsAvail deallocSN hdealloc)
      forget_hdr24 $elemPtr; close_join_call $rbFrame, hcs, _hnext)

set_option hygiene false in
local macro "step_inline_vec" callerAtom:term "," rbFrame:ident "," elemPtr:term "," vecVal:term ","
    cbzOff:num "," callOff:num "," nextOff:num : tactic =>
  `(tactic| join_at $callerAtom, $nextOff, $rbFrame =>
    refine reaches_open_byteVec $elemPtr ($vecVal) (by sep_frame; exact Entails.rfl)
      fun cap_iv buf_iv hlen_iv hcap_iv _ _ => ?_
    sym_steps to $cbzOff; sym_branch hcbz_v
    · rcases (cap_ofNat64_eq_zero_iff hcap_iv).mp hcbz_v with rfl; simp only [ite_true]
      forget_hdr24 $elemPtr; close_join_nocall $rbFrame, _hnext
    · have hc_ne : cap_iv ≠ 0 := fun h0 => by subst h0; simp at hcbz_v
      simp only [hc_ne, ite_false]; forget_pts buf_iv, ($vecVal).length, rfl
      merge_uninit buf_iv, ($vecVal).length, (cap_iv - ($vecVal).length)
      rw [show ($vecVal).length + (cap_iv - ($vecVal).length) = cap_iv by omega]
      have _hv := hpl.no_veneers ($callerAtom).id $callOff
      sym_steps to $callOff
      sym_call (dealloc_no_refund_ok m buf_iv cap_iv physAvail slotsAvail deallocSN hdealloc)
      (try sym_steps to $nextOff); forget_hdr24 $elemPtr; close_join_call $rbFrame, hcs, _hnext)

/-! ## 2. `drop_in_place<Option<pqrpb::unchunked::Ct1Sent>>` (`dropOptPbCt1SentAtom`, `39i`) -/

/-- Fixed-budget `AbiCallOk` contract for `drop_glue<Option<pqrpb::unchunked::Ct1Sent>>` (`0x80` B). -/
theorem drop_opt_pb_ct1_sent_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (opt : Option V1State.Unchunked.Ct1Sent) (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropOptPbCt1SentAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x80
        (OptUnchunkedCt1SentPBOwn m.Block ptr .full opt) physAvail slotsAvail (32 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropOptPbCt1SentAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have _hv8c := hpl.no_veneers dropOptPbCt1SentAtom.id 0x8c
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [dropGlueFixedSpec]; sym_open_inv as ⟨hx0⟩; subst hx0
  cases opt with
  | none =>
    dsimp only [OptUnchunkedCt1SentPBOwn]; open_niche rb0.x0, vecNoneNicheWord, 120
    sym_stack_alloc 32; sym_steps to 0x98; sym_stack_free
    forget_niche rb0.x0, vecNoneNicheWord, 128; sym_ret
  | some u =>
    dsimp only [OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]; sym_open_inv
    sym_stack_alloc 32
    refine reaches_open_byteVec rb0.x0 u.hdr (by sep_frame; exact Entails.rfl)
      fun cap_0 buf_0 hlen_0 hcap_0 _ _ => ?_
    sym_steps to 0x14; sym_branch hcmn0
    · exfalso; rw [ofNat64_add_k_ne_zero hcap_0 (k := 1) (by decide) (by decide)] at hcmn0
      exact Bool.false_ne_true hcmn0
    · let rbFrame : MachineRegs :=
        { rb0 with x19 := rb0.x0, x20 := BitVec.ofNat 64 cap_0,
                   x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 }
      join_at dropOptPbCt1SentAtom, 0x4c, rbFrame =>
        cases _hopt : u.auth with
        | none =>
          dsimp only [OptProtoAuthenticatorOwn]; open_niche (rb0.x0 + 0x48#64), vecNoneNicheWord, 40
          sym_steps to 0x4c; forget_niche (rb0.x0 + 0x48#64), vecNoneNicheWord, 48
          close_join_nocall rbFrame, _hnext
        | some auth =>
          dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]; sym_open_inv
          refine reaches_open_byteVec (rb0.x0 + 0x48#64) auth.rootKey (by sep_frame; exact Entails.rfl)
            fun cap_rk buf_rk hlen_rk hcap_rk _ _ => ?_
          sym_steps to 0x24; sym_branch hcmn_a
          · exfalso; rw [ofNat64_add_k_ne_zero hcap_rk (k := 1) (by decide) (by decide)] at hcmn_a
            exact Bool.false_ne_true hcmn_a
          · step_vec_after_cap dropOptPbCt1SentAtom, rbFrame, (rb0.x0 + 0x48#64), auth.rootKey,
              cap_rk, buf_rk, hlen_rk, hcap_rk, 0x34
            step_inline_vec dropOptPbCt1SentAtom, rbFrame, ((rb0.x0 + 0x48#64) + 24#64), auth.macKey,
              0x3c, 0x48, 0x4c
            merge_uninit (rb0.x0 + 0x48#64), 24, 24; close_join_nocall rbFrame, _hnext
      sym_steps to 0x4c
      step_vec_after_cap dropOptPbCt1SentAtom, rbFrame, rb0.x0, u.hdr, cap_0, buf_0, hlen_0, hcap_0, 0x5c
      step_inline_vec dropOptPbCt1SentAtom, rbFrame, (rb0.x0 + 0x18#64), u.es, 0x64, 0x70, 0x74
      merge_uninit rb0.x0, 24, 24
      refine reaches_open_byteVec (rb0.x0 + 0x30#64) u.ct1 (by sep_frame; exact Entails.rfl)
        fun cap_2 buf_2 hlen_2 hcap_2 _ _ => ?_
      sym_steps to 0x78; sym_branch hcbz_v2
      · rcases (cap_ofNat64_eq_zero_iff hcap_2).mp hcbz_v2 with rfl; simp only [ite_true]
        sym_steps to 0x98; sym_stack_free; forget_hdr24 (rb0.x0 + 0x30#64)
        forget_u64 (rb0.x0 + 0x78#64), u.epoch; merge_uninit rb0.x0, 48, 24
        merge_uninit rb0.x0, 72, 48; merge_uninit rb0.x0, 120, 8; sym_ret
      · have hc_ne : cap_2 ≠ 0 := fun h0 => by subst h0; simp at hcbz_v2
        simp only [hc_ne, ite_false]; forget_pts buf_2, u.ct1.length, rfl
        merge_uninit buf_2, u.ct1.length, (cap_2 - u.ct1.length)
        rw [show u.ct1.length + (cap_2 - u.ct1.length) = cap_2 by omega]
        sym_steps to 0x8c; sym_stack_free
        forget_hdr24 (rb0.x0 + 0x30#64); forget_u64 (rb0.x0 + 0x78#64), u.epoch
        merge_uninit rb0.x0, 48, 24; merge_uninit rb0.x0, 72, 48; merge_uninit rb0.x0, 120, 8
        sym_call (dealloc_no_refund_ok m buf_2 cap_2 physAvail slotsAvail deallocSN hdealloc)

/-! ## 3. `drop_in_place<pqrpb::Chain>` (`dropPbChainAtom`, `56i`) -/

set_option hygiene false in
local macro "step_epb_dir" rbFrame:ident "," dirPtr:term "," optDir:term "," cmnOff:num ","
    cbz1Off:num "," call1Off:num "," cbz2Off:num "," call2Off:num "," doneOff:num : tactic =>
  `(tactic| join_at dropPbChainAtom, $doneOff, $rbFrame =>
    cases _hdir : $optDir with
    | none =>
      dsimp only [OptEpochDirectionPBOwn]; open_niche $dirPtr, vecNoneNicheWord, 48
      sym_steps to $doneOff; forget_niche $dirPtr, vecNoneNicheWord, 56
      close_join_nocall $rbFrame, _hnext
    | some pb =>
      dsimp only [OptEpochDirectionPBOwn, EpochDirectionPBOwn]; sym_open_inv
      have hpad_len : pad.length = 4 := by assumption
      refine reaches_open_byteVec $dirPtr pb.next (by sep_frame; exact Entails.rfl)
        fun cap_nx buf_nx hlen_nx hcap_nx _ _ => ?_
      sym_steps to $cmnOff; sym_branch hcmn
      · exfalso; rw [ofNat64_add_k_ne_zero hcap_nx (k := 1) (by decide) (by decide)] at hcmn
        exact Bool.false_ne_true hcmn
      · sym_steps to $cbz1Off
        step_vec_after_cap dropPbChainAtom, $rbFrame, $dirPtr, pb.next, cap_nx, buf_nx, hlen_nx, hcap_nx, $call1Off
        step_inline_vec dropPbChainAtom, $rbFrame, ($dirPtr + 0x18#64), pb.prev, $cbz2Off, $call2Off, $doneOff
        forget_dir_shell $dirPtr, pb.ctr, hpad_len; close_join_nocall $rbFrame, _hnext)

private theorem drop_pb_chain_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (physAvail slotsAvail deallocSN : Nat) (hpl : CliSpqrSendPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropPbChainAtom pl) (hdealloc : DeallocOk pl ctx m deallocSN)
    (spFrame keep19 keep20 : BitVec 64) (rb0 : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0) :
    ∀ (e : ChainEpochPB) (rest : List ChainEpochPB) (elemPtr : BitVec 64) (rb : MachineRegs),
      (e :: rest).length < 2 ^ 63 → elemPtr.toNat + (e :: rest).length * 112 ≤ 2 ^ 64 →
      rb.sp = spFrame → rb.x19 = keep19 → rb.x20 = keep20 →
      rb.x21 = BitVec.ofNat 64 (e :: rest).length → rb.x22 = elemPtr + 0x38#64 → CsAboveX22 rb0 rb →
      ReachesAt onExit (pl.atomAddr dropPbChainAtom.id + 0x30#64) (pl.atomAddr dropPbChainAtom.id + 0x94#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame deallocSN ∗ ChainEpochPBOwn m.Block elemPtr .full e ∗
          ChainEpochPBSliceOwn m.Block (elemPtr + 0x70#64) .full rest ∗ m.Heap physAvail slotsAvail)
        (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = keep19 ∧ rb'.x20 = keep20 ∧ CsAboveX22 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame deallocSN ∗
          ptsToUninit elemPtr ((e :: rest).length * 112) ∗ m.Heap physAvail slotsAvail)
  | e, rest, elemPtr, rb, hlen, hbnd, hsp_rb, hx19, hx20, hx21, hx22, hcs0 => by
    unfold ReachesAt
    have hone : ReachesAt onExit (pl.atomAddr dropPbChainAtom.id + 0x30#64)
        (pl.atomAddr dropPbChainAtom.id + 0x24#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame deallocSN ∗
          ChainEpochPBOwn m.Block elemPtr .full e ∗ m.Heap physAvail slotsAvail)
        (∃ₛ rb1 : MachineRegs,
          ⌜rb1.sp = spFrame ∧ rb1.x19 = keep19 ∧ rb1.x20 = keep20 ∧
            rb1.x21 = BitVec.ofNat 64 (e :: rest).length ∧
            rb1.x22 = elemPtr + 0x38#64 ∧ CsAboveX22 rb0 rb1⌝ ∗ regsOwn rb1 ∗
          StackBelow spFrame deallocSN ∗ ptsToUninit elemPtr 112 ∗ m.Heap physAvail slotsAvail) := by
      unfold ReachesAt; dsimp only [ChainEpochPBOwn]; sym_open_inv
      (conv in regsOwn rb => rw [regs_with_sp_x19_to_x22 hsp_rb hx19 hx20 hx21 hx22]); sym_bind_regs rbFrame
      step_epb_dir rbFrame, elemPtr, e.send, 0x38, 0x3c, 0x48, 0x50, 0x5c, 0x60
      step_epb_dir rbFrame, (elemPtr + 0x38#64), e.recv, 0x68, 0x6c, 0x78, 0x80, 0x8c, 0x24
      merge_uninit elemPtr, 56, 56; sym_bind_regs rbCur; sym_pack_post [rbCur]
      exact cs22_step (cs22_call (cs22_step hcs0 {}) ‹CalleeSavedPreserved rbFrame _›) {}
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hone ?_
    sym_open_inv as ⟨rb1, hsp1, hx19_1, hx20_1, hx21_1, hx22_1, hcs1⟩
    (conv in regsOwn rb1 => rw [regs_with_sp_x19_to_x22 hsp1 hx19_1 hx20_1 hx21_1 hx22_1])
    cases rest with
    | nil =>
      sym_steps to 0x94; simp only [ChainEpochPBSliceOwn, List.length_singleton, Nat.one_mul]
      sym_bind_regs rbCur; sym_pack_post [rbCur]; exact cs22_step hcs1 {}
    | cons e2 rest2 =>
      sym_steps to 0x2c; sym_branch hbeq
      · exfalso; simp only [List.length_cons] at hlen hbeq
        have := (ofNat64_eq_one_iff (by omega)).mp hbeq; omega
      · dsimp only [ChainEpochPBSliceOwn]
        have hsub := ofNat64_sub_one (n := (e :: e2 :: rest2).length) (by simp) (by omega)
        sym_bind_regs rbNext
        have hnext22 : rbNext.x22 = (elemPtr + 0x70#64) + 0x38#64 := by
          change elemPtr + 168#64 = (elemPtr + 112#64) + 56#64; rw [BitVec.add_assoc]; rfl
        have hih := drop_pb_chain_loop m physAvail slotsAvail deallocSN hpl hcode hdealloc
          spFrame keep19 keep20 rb0 hsp_al e2 rest2 (elemPtr + 0x70#64) rbNext
          (by simp only [List.length_cons] at hlen ⊢; omega)
          (add_ofNat_bound (a := 112) (b := (e2 :: rest2).length * 112)
            (by simp only [List.length_cons] at hbnd ⊢; omega))
          rfl rfl rfl (by simpa [List.length_cons] using hsub) hnext22 (cs22_step hcs1 {})
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hih ?_
        sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩
        merge_uninit elemPtr, 112, ((e2 :: rest2).length * 112)
        rw [show 112 + (e2 :: rest2).length * 112 = (e :: e2 :: rest2).length * 112 by
          simp only [List.length_cons]; omega]; sym_pack_post [rb']

set_option hygiene false in
local macro "finish_pb_chain_nr" ptr:term "," pb:ident : tactic =>
  `(tactic| (
    refine reaches_open_byteVec ($ptr + 0x18#64) ($pb).nextRoot (by sep_frame; exact Entails.rfl)
      fun cap_nr buf_nr hlen_nr hcap_nr _ _ => ?_
    sym_steps to 0xb4; sym_branch hcbz_nr
    · rcases (cap_ofNat64_eq_zero_iff hcap_nr).mp hcbz_nr with rfl; simp only [ite_true]
      sym_steps to 0xdc; sym_stack_free; rw [Nat.add_comm deallocSN 48]
      refine reaches_forget_chainPb_shell $ptr _ _ _ _ _ _ ($pb).currentEpoch ($pb).sendEpoch
        ($pb).params ($pb).direction (by sep_frame; exact Entails.rfl) ?_; sym_ret
    · have hnr_ne : cap_nr ≠ 0 := fun h0 => by subst h0; simp at hcbz_nr
      simp only [hnr_ne, ite_false]; forget_pts buf_nr, ($pb).nextRoot.length, rfl
      merge_uninit buf_nr, ($pb).nextRoot.length, (cap_nr - ($pb).nextRoot.length)
      rw [show ($pb).nextRoot.length + (cap_nr - ($pb).nextRoot.length) = cap_nr by omega]
      sym_steps to 0xcc; sym_stack_free; rw [Nat.add_comm deallocSN 48]
      refine reaches_forget_chainPb_shell $ptr _ _ _ _ _ _ ($pb).currentEpoch ($pb).sendEpoch
        ($pb).params ($pb).direction (by sep_frame; exact Entails.rfl) ?_
      sym_call (dealloc_no_refund_ok m buf_nr cap_nr physAvail slotsAvail deallocSN hdealloc)))

/-- Fixed-budget `AbiCallOk` contract for `drop_glue<pqrpb::Chain>` (`0x50 = 80` B). -/
theorem drop_pb_chain_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (pb : ChainPB) (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropPbChainAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x50
        (ChainPBOwn m.Block ptr .full pb) physAvail slotsAvail (48 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropPbChainAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have _hvac := hpl.no_veneers dropPbChainAtom.id 0xac
  have _hvcc := hpl.no_veneers dropPbChainAtom.id 0xcc
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [dropGlueFixedSpec]; sym_open_inv as ⟨hx0⟩; subst hx0
  dsimp only [ChainPBOwn]; sym_open_inv
  have hlinks_le : pb.links.length ≤ cap := by assumption
  have hc112 : cap * 112 < 2 ^ 63 := by assumption
  have hcap63 : cap < 2 ^ 63 := by omega
  simp only [↓reduceIte]; sym_stack_alloc 48; rw [Nat.add_sub_cancel_left]
  have hsp_al : (rb0.sp - 48#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 48 ≤ rb0.sp.toNat; omega)]
    change (rb0.sp.toNat - 48) % 16 = 0; omega
  cases hlinks : pb.links with
  | nil =>
    simp only [hlinks, List.length_nil] at hlinks_le ⊢
    sym_steps to 0x98; sym_branch hcbz_c
    · rcases (cap_ofNat64_eq_zero_iff hcap63).mp hcbz_c with rfl; simp only [ite_true]
      finish_pb_chain_nr rb0.x0, pb
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz_c
      simp only [hc_ne, ite_false, ChainEpochPBSliceOwn, emp_sepConj, Nat.zero_mul, BitVec.add_zero, Nat.sub_zero]
      sym_steps to 0xac; rw [lsl7_sub_lsl4 hc112]
      sym_call (dealloc_no_refund_ok m bufPtr (cap * 112) physAvail slotsAvail deallocSN hdealloc)
      finish_pb_chain_nr rb0.x0, pb
  | cons e rest =>
    rw [hlinks] at hlinks_le
    have hc_ne : cap ≠ 0 := by simp only [List.length_cons] at hlinks_le; omega
    simp only [hc_ne, ite_false]; sym_steps to 0x18; sym_branch hcbz_l
    · exfalso; simp only [List.length_cons] at hlinks_le hcbz_l
      have := (cap_ofNat64_eq_zero_iff (by omega)).mp hcbz_l; omega
    · sym_steps to 0x30; dsimp only [ChainEpochPBSliceOwn]; sym_bind_regs rbEntry
      have hloop := drop_pb_chain_loop m physAvail slotsAvail deallocSN hpl hcode hdealloc
        (rb0.sp - 48#64) rb0.x0 bufPtr rb0 hsp_al e rest bufPtr rbEntry
        (by simp only [List.length_cons] at hlinks_le ⊢; omega)
        (by simp only [List.length_cons] at *; omega) rfl rfl rfl rfl rfl {}
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hloop ?_
      sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩; unfold CsAboveX22 at hcs'
      (conv in regsOwn rb' => rw [regs_with_sp_x19_x20 hsp' hx19' hx20'])
      sym_steps to 0x98; sym_branch hcbz_c
      · exfalso; exact hc_ne ((cap_ofNat64_eq_zero_iff hcap63).mp hcbz_c)
      · merge_uninit bufPtr, ((e :: rest).length * 112), ((cap - (e :: rest).length) * 112)
        rw [show (e :: rest).length * 112 + (cap - (e :: rest).length) * 112 = cap * 112 by
          have := Nat.add_sub_of_le hlinks_le; rw [← Nat.add_mul, this]]
        sym_steps to 0xac; rw [lsl7_sub_lsl4 hc112]
        sym_call (dealloc_no_refund_ok m bufPtr (cap * 112) physAvail slotsAvail deallocSN hdealloc)
        finish_pb_chain_nr rb0.x0, pb

/-! ## 4. `drop_in_place<Option<pqrpb::PolynomialEncoder>>` (`dropOptPbPolyEncoderAtom`, `57i`) -/

set_option hygiene false in
local macro "step_enc_vec_one" callOff:num "," backOff:num "," rwRegs:tactic : tactic =>
  `(tactic| (
    unfold ReachesAt
    refine reaches_open_byteVec elemPtr v0 (by sep_frame; exact Entails.rfl)
      fun cap bufPtr hlen_v1 hcap63_v1 _ _ => ?_
    $rwRegs; sym_step; sym_branch hcbz
    · rcases (cap_ofNat64_eq_zero_iff hcap63_v1).mp hcbz with rfl; simp only [ite_true]
      forget_hdr24 elemPtr; sym_bind_regs rbCur; sym_pack_post [rbCur]; exact cs23_step hcs0 {}
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz
      simp only [hc_ne, ite_false]; forget_pts bufPtr, v0.length, rfl
      merge_uninit bufPtr, v0.length, (cap - v0.length)
      rw [show v0.length + (cap - v0.length) = cap by omega]; sym_steps to $callOff
      sym_call (dealloc_no_refund_ok m bufPtr cap physAvail slotsAvail deallocSN hdealloc)
      sym_steps to $backOff; forget_hdr24 elemPtr; sym_bind_regs rbCur; sym_pack_post [rbCur]
      exact cs23_step (cs23_call (cs23_step hcs0 {}) (cs_patched hcs)) {}))

set_option hygiene false in
local macro "finish_enc_vec_loop" doneOff:num "," cmpOff:num "," recCall:term : tactic =>
  `(tactic| (
    cases rest0 with
    | nil =>
      sym_steps to $doneOff
      simp only [SpqrByteVecSliceOwn, RustVecU8SliceOwn, List.length_singleton, Nat.one_mul]
      sym_bind_regs rbCur; sym_pack_post [rbCur]; exact cs23_step hcs1 {}
    | cons v2 rest2 =>
      sym_steps to $cmpOff; sym_branch hbeq
      · exfalso; simp only [List.length_cons] at hlen hbeq
        have := (ofNat64_eq_one_iff (by omega)).mp hbeq; omega
      · dsimp only [SpqrByteVecSliceOwn, RustVecU8SliceOwn]
        have hsub := ofNat64_sub_one (n := (v0 :: v2 :: rest2).length) (by simp) (by omega)
        sym_bind_regs rbNext
        have hnextPtr : elemPtr + 32#64 = (elemPtr + 24#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
        have hih := $recCall
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hih ?_
        sym_open_inv; merge_uninit elemPtr, 24, ((v2 :: rest2).length * 24)
        rw [show 24 + (v2 :: rest2).length * 24 = (v0 :: v2 :: rest2).length * 24 by
          simp only [List.length_cons]; omega]; sym_pack_post [rb']))

private theorem drop_opt_enc_pts_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (physAvail slotsAvail deallocSN : Nat) (hpl : CliSpqrSendPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropOptPbPolyEncoderAtom pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) (spFrame keep19 keep20 keep21 : BitVec 64)
    (rb0 : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0) :
    ∀ (v0 : List (BitVec 8)) (rest0 : List (List (BitVec 8))) (elemPtr : BitVec 64) (rb : MachineRegs),
      (v0 :: rest0).length < 2 ^ 63 → elemPtr.toNat + (v0 :: rest0).length * 24 ≤ 2 ^ 64 →
      rb.sp = spFrame → rb.x19 = keep19 → rb.x20 = keep20 → rb.x21 = keep21 →
      rb.x22 = BitVec.ofNat 64 (v0 :: rest0).length → rb.x23 = elemPtr + 8#64 → CsAboveX23 rb0 rb →
      ReachesAt onExit (pl.atomAddr dropOptPbPolyEncoderAtom.id + 0x40#64)
        (pl.atomAddr dropOptPbPolyEncoderAtom.id + 0x58#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame deallocSN ∗ SpqrByteVecOwn m.Block elemPtr .full v0 ∗
          SpqrByteVecSliceOwn m.Block (elemPtr + 24#64) .full rest0 ∗ m.Heap physAvail slotsAvail)
        (∃ₛ rb' : MachineRegs,
          ⌜rb'.sp = spFrame ∧ rb'.x19 = keep19 ∧ rb'.x20 = keep20 ∧ rb'.x21 = keep21 ∧ CsAboveX23 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame deallocSN ∗
          ptsToUninit elemPtr ((v0 :: rest0).length * 24) ∗ m.Heap physAvail slotsAvail)
  | v0, rest0, elemPtr, rb, hlen, hbnd, hsp_rb, hx19, hx20, hx21, hx22, hx23, hcs0 => by
    unfold ReachesAt; have _hv50 := hpl.no_veneers dropOptPbPolyEncoderAtom.id 0x50
    have hone : ReachesAt onExit (pl.atomAddr dropOptPbPolyEncoderAtom.id + 0x40#64)
        (pl.atomAddr dropOptPbPolyEncoderAtom.id + 0x34#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame deallocSN ∗
          SpqrByteVecOwn m.Block elemPtr .full v0 ∗ m.Heap physAvail slotsAvail)
        (∃ₛ rb1 : MachineRegs,
          ⌜rb1.sp = spFrame ∧ rb1.x19 = keep19 ∧ rb1.x20 = keep20 ∧ rb1.x21 = keep21 ∧
            rb1.x22 = BitVec.ofNat 64 (v0 :: rest0).length ∧ rb1.x23 = elemPtr + 8#64 ∧ CsAboveX23 rb0 rb1⌝ ∗
          regsOwn rb1 ∗ StackBelow spFrame deallocSN ∗ ptsToUninit elemPtr 24 ∗ m.Heap physAvail slotsAvail) := by
      step_enc_vec_one 0x50, 0x34, (conv in regsOwn rb => rw [regs_with_sp_x19_to_x23 hsp_rb hx19 hx20 hx21 hx22 hx23])
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hone ?_
    sym_open_inv as ⟨rb1, hsp1, hx19_1, hx20_1, hx21_1, hx22_1, hx23_1, hcs1⟩
    (conv in regsOwn rb1 => rw [regs_with_sp_x19_to_x23 hsp1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1])
    finish_enc_vec_loop 0x58, 0x3c,
      (drop_opt_enc_pts_loop m physAvail slotsAvail deallocSN hpl hcode hdealloc
        spFrame keep19 keep20 keep21 rb0 hsp_al v2 rest2 (elemPtr + 24#64) rbNext
        (by simp only [List.length_cons] at hlen ⊢; omega)
        (add_ofNat_bound (a := 24) (b := (v2 :: rest2).length * 24)
          (by simp only [List.length_cons] at hbnd ⊢; omega))
        rfl rfl rfl rfl (by simpa [List.length_cons] using hsub) hnextPtr (cs23_step hcs1 {}))

private theorem drop_opt_enc_polys_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (physAvail slotsAvail deallocSN : Nat) (hpl : CliSpqrSendPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropOptPbPolyEncoderAtom pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) (spFrame keep19 keep20 : BitVec 64)
    (rb0 : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0) :
    ∀ (v0 : List (BitVec 8)) (rest0 : List (List (BitVec 8))) (elemPtr : BitVec 64) (rb : MachineRegs),
      (v0 :: rest0).length < 2 ^ 63 → elemPtr.toNat + (v0 :: rest0).length * 24 ≤ 2 ^ 64 →
      rb.sp = spFrame → rb.x19 = keep19 → rb.x20 = keep20 →
      rb.x21 = BitVec.ofNat 64 (v0 :: rest0).length → rb.x22 = elemPtr + 8#64 → CsAboveX23 rb0 rb →
      ReachesAt onExit (pl.atomAddr dropOptPbPolyEncoderAtom.id + 0x8c#64)
        (pl.atomAddr dropOptPbPolyEncoderAtom.id + 0xa4#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame deallocSN ∗ SpqrByteVecOwn m.Block elemPtr .full v0 ∗
          SpqrByteVecSliceOwn m.Block (elemPtr + 24#64) .full rest0 ∗ m.Heap physAvail slotsAvail)
        (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = keep19 ∧ rb'.x20 = keep20 ∧ CsAboveX23 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame deallocSN ∗
          ptsToUninit elemPtr ((v0 :: rest0).length * 24) ∗ m.Heap physAvail slotsAvail)
  | v0, rest0, elemPtr, rb, hlen, hbnd, hsp_rb, hx19, hx20, hx21, hx22, hcs0 => by
    unfold ReachesAt; have _hv9c := hpl.no_veneers dropOptPbPolyEncoderAtom.id 0x9c
    have hone : ReachesAt onExit (pl.atomAddr dropOptPbPolyEncoderAtom.id + 0x8c#64)
        (pl.atomAddr dropOptPbPolyEncoderAtom.id + 0x80#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame deallocSN ∗
          SpqrByteVecOwn m.Block elemPtr .full v0 ∗ m.Heap physAvail slotsAvail)
        (∃ₛ rb1 : MachineRegs,
          ⌜rb1.sp = spFrame ∧ rb1.x19 = keep19 ∧ rb1.x20 = keep20 ∧
            rb1.x21 = BitVec.ofNat 64 (v0 :: rest0).length ∧ rb1.x22 = elemPtr + 8#64 ∧ CsAboveX23 rb0 rb1⌝ ∗
          regsOwn rb1 ∗ StackBelow spFrame deallocSN ∗ ptsToUninit elemPtr 24 ∗ m.Heap physAvail slotsAvail) := by
      step_enc_vec_one 0x9c, 0x80, (conv in regsOwn rb => rw [regs_with_sp_x19_to_x22 hsp_rb hx19 hx20 hx21 hx22])
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hone ?_
    sym_open_inv as ⟨rb1, hsp1, hx19_1, hx20_1, hx21_1, hx22_1, hcs1⟩
    (conv in regsOwn rb1 => rw [regs_with_sp_x19_to_x22 hsp1 hx19_1 hx20_1 hx21_1 hx22_1])
    finish_enc_vec_loop 0xa4, 0x88,
      (drop_opt_enc_polys_loop m physAvail slotsAvail deallocSN hpl hcode hdealloc
        spFrame keep19 keep20 rb0 hsp_al v2 rest2 (elemPtr + 24#64) rbNext
        (by simp only [List.length_cons] at hlen ⊢; omega)
        (add_ofNat_bound (a := 24) (b := (v2 :: rest2).length * 24)
          (by simp only [List.length_cons] at hbnd ⊢; omega))
        rfl rfl rfl (by simpa [List.length_cons] using hsub) hnextPtr (cs23_step hcs1 {}))

/-- Fixed-budget `AbiCallOk` contract for `drop_glue<Option<pqrpb::PolynomialEncoder>>` (`0x38` B). -/
theorem drop_opt_pb_poly_encoder_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (opt : Option PolynomialEncoder) (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropOptPbPolyEncoderAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x38
        (OptPolyEncoderPBOwn m.Block ptr .full opt) physAvail slotsAvail (64 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropOptPbPolyEncoderAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have _hv6c := hpl.no_veneers dropOptPbPolyEncoderAtom.id 0x6c
  have _hvcc := hpl.no_veneers dropOptPbPolyEncoderAtom.id 0xcc
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [dropGlueFixedSpec]; sym_open_inv as ⟨hx0⟩; subst hx0
  cases opt with
  | none =>
    dsimp only [OptPolyEncoderPBOwn]; open_niche rb0.x0, vecNoneNicheWord, 48
    sym_stack_alloc 64; sym_steps to 0xe0; sym_stack_free
    forget_niche rb0.x0, vecNoneNicheWord, 56; sym_ret
  | some pbRaw =>
    dsimp only [OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, ProtoPolyEncoderOwn]
    set pb := pbToProtoPolyEncoder pbRaw; sym_open_inv
    have hpad_len : pad.length = 4 := by assumption
    sym_stack_alloc 64
    have hsp_al : (rb0.sp - 64#64).toNat % 16 = 0 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 64 ≤ rb0.sp.toNat; omega)]
      change (rb0.sp.toNat - 64) % 16 = 0; omega
    have hpts_phase : ReachesAt onExit
        (pl.atomAddr dropOptPbPolyEncoderAtom.id + 0x14#64)
        (pl.atomAddr dropOptPbPolyEncoderAtom.id + 0x70#64)
        (ctx ∗ regsOwn { rb0 with x29 := rb0.sp - 64#64, sp := rb0.sp - 64#64 } ∗
          StackBelow (rb0.sp - 64#64) deallocSN ∗
          SpqrNestedByteVecOwn m.Block rb0.x0 .full pb.pts ∗ m.Heap physAvail slotsAvail)
        (∃ₛ rbA : MachineRegs, ⌜rbA.sp = rb0.sp - 64#64 ∧ rbA.x19 = rb0.x0 ∧ CsAboveX23 rb0 rbA⌝ ∗
          regsOwn rbA ∗ StackBelow (rb0.sp - 64#64) deallocSN ∗
          ptsToUninit rb0.x0 24 ∗ m.Heap physAvail slotsAvail) := by
      unfold ReachesAt
      refine reaches_open_nestedVec rb0.x0 pb.pts (by sep_frame; exact Entails.rfl)
        fun cap bufPtr hlen_pts hc24 _ _ _ => ?_
      have hcap63 : cap < 2 ^ 63 := by omega
      sym_steps to 0x1c; sym_branch hcmn
      · exfalso; rw [ofNat64_add_k_ne_zero hcap63 (k := 1) (by decide) (by decide)] at hcmn
        exact Bool.false_ne_true hcmn
      · cases hpts : pb.pts with
        | nil =>
          simp only [hpts, List.length_nil] at hlen_pts ⊢; sym_steps to 0x58; sym_branch hcbz_c
          · rcases (cap_ofNat64_eq_zero_iff hcap63).mp hcbz_c with rfl; simp only [ite_true]
            forget_hdr24 rb0.x0; sym_bind_regs rbCur; sym_pack_post [rbCur]; exact {}
          · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz_c
            simp only [hc_ne, ite_false, SpqrByteVecSliceOwn, RustVecU8SliceOwn, emp_sepConj,
              Nat.zero_mul, BitVec.add_zero, Nat.sub_zero]
            sym_steps to 0x6c; have _hm24 := mul24_cap_toNat hc24
            sym_call (dealloc_no_refund_ok m bufPtr (cap * 24) physAvail slotsAvail deallocSN hdealloc)
            forget_hdr24 rb0.x0; sym_bind_regs rbCur; sym_pack_post [rbCur]
            exact cs23_step (cs23_call {} (cs_patched hcs)) {}
        | cons v rest =>
          rw [hpts] at hlen_pts
          have hc_ne : cap ≠ 0 := by simp only [List.length_cons] at hlen_pts; omega
          simp only [hc_ne, ite_false]; sym_steps to 0x28; sym_branch hcbz_l
          · exfalso; simp only [List.length_cons] at hlen_pts hcbz_l
            have := (cap_ofNat64_eq_zero_iff (by omega)).mp hcbz_l; omega
          · sym_steps to 0x40; dsimp only [SpqrByteVecSliceOwn, RustVecU8SliceOwn]; sym_bind_regs rbL0
            have hloop := drop_opt_enc_pts_loop m physAvail slotsAvail deallocSN hpl hcode hdealloc
              (rb0.sp - 64#64) rb0.x0 bufPtr (BitVec.ofNat 64 cap) rb0 hsp_al v rest bufPtr rbL0
              (by simp only [List.length_cons] at hlen_pts ⊢; omega)
              (by simp only [List.length_cons] at *; omega) rfl rfl rfl rfl rfl rfl {}
            refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hloop ?_
            sym_open_inv as ⟨rb', hsp', hx19', hx20', hx21', hcs'⟩
            (conv in regsOwn rb' => rw [regs_with_sp_x19_to_x22 hsp' hx19' hx20' hx21' rfl])
            sym_steps to 0x58; sym_branch hcbz_c
            · exfalso; exact hc_ne ((cap_ofNat64_eq_zero_iff hcap63).mp hcbz_c)
            · merge_uninit bufPtr, ((v :: rest).length * 24), ((cap - (v :: rest).length) * 24)
              rw [show (v :: rest).length * 24 + (cap - (v :: rest).length) * 24 = cap * 24 by
                have := Nat.add_sub_of_le hlen_pts; rw [← Nat.add_mul, this]]
              sym_steps to 0x6c; have _hm24 := mul24_cap_toNat hc24
              sym_call (dealloc_no_refund_ok m bufPtr (cap * 24) physAvail slotsAvail deallocSN hdealloc)
              forget_hdr24 rb0.x0; sym_bind_regs rbCur; sym_pack_post [rbCur]
              exact cs23_step (cs23_call (cs23_step hcs' {}) (cs_patched hcs)) {}
    sym_steps to 0x14
    refine reaches_bind_framed (by rw [Nat.add_sub_cancel_left]; sep_frame; exact Entails.rfl) hpts_phase ?_
    sym_open_inv as ⟨rbA, hspA, hx19A, hcsA⟩
    refine reaches_open_nestedVec (rb0.x0 + 0x18#64) pb.polys (by sep_frame; exact Entails.rfl)
      fun cap bufPtr hlen_po hc24_2 _ _ _ => ?_
    have hcap63_2 : cap < 2 ^ 63 := by omega
    (conv in regsOwn rbA => rw [regs_with_sp_x19 hspA hx19A])
    cases hpo : pb.polys with
    | nil =>
      simp only [hpo, List.length_nil] at hlen_po ⊢; sym_steps to 0xa8; sym_branch hcbz_c2
      · rcases (cap_ofNat64_eq_zero_iff hcap63_2).mp hcbz_c2 with rfl; simp only [ite_true]
        unfold CsAboveX23 at hcsA; sym_steps to 0xe0; sym_stack_free; rw [Nat.add_comm deallocSN 64]
        forget_hdr24 (rb0.x0 + 0x18#64); forget_dir_shell rb0.x0, pb.idx, hpad_len; sym_ret
      · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz_c2
        simp only [hc_ne, ite_false, SpqrByteVecSliceOwn, RustVecU8SliceOwn, emp_sepConj,
          Nat.zero_mul, BitVec.add_zero, Nat.sub_zero]
        unfold CsAboveX23 at hcsA; sym_steps to 0xcc; sym_stack_free
        have _hm24 := mul24_cap_toNat hc24_2; rw [Nat.add_comm deallocSN 64]
        forget_hdr24 (rb0.x0 + 0x18#64); forget_dir_shell rb0.x0, pb.idx, hpad_len
        sym_call (dealloc_no_refund_ok m bufPtr (cap * 24) physAvail slotsAvail deallocSN hdealloc)
    | cons v rest =>
      rw [hpo] at hlen_po
      have hc_ne : cap ≠ 0 := by simp only [List.length_cons] at hlen_po; omega
      simp only [hc_ne, ite_false]; sym_steps to 0x74; sym_branch hcbz_l2
      · exfalso; simp only [List.length_cons] at hlen_po hcbz_l2
        have := (cap_ofNat64_eq_zero_iff (by omega)).mp hcbz_l2; omega
      · sym_steps to 0x8c; dsimp only [SpqrByteVecSliceOwn, RustVecU8SliceOwn]; sym_bind_regs rbL2
        have hloop2 := drop_opt_enc_polys_loop m physAvail slotsAvail deallocSN hpl hcode hdealloc
          (rb0.sp - 64#64) rb0.x0 bufPtr rb0 hsp_al v rest bufPtr rbL2
          (by simp only [List.length_cons] at hlen_po ⊢; omega)
          (by simp only [List.length_cons] at *; omega) rfl rfl rfl rfl rfl (cs23_step hcsA {})
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hloop2 ?_
        sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩; unfold CsAboveX23 at hcs'
        (conv in regsOwn rb' => rw [regs_with_sp_x19_x20 hsp' hx19' hx20'])
        sym_steps to 0xa8; sym_branch hcbz_c2
        · exfalso; exact hc_ne ((cap_ofNat64_eq_zero_iff hcap63_2).mp hcbz_c2)
        · merge_uninit bufPtr, ((v :: rest).length * 24), ((cap - (v :: rest).length) * 24)
          rw [show (v :: rest).length * 24 + (cap - (v :: rest).length) * 24 = cap * 24 by
            have := Nat.add_sub_of_le hlen_po; rw [← Nat.add_mul, this]]
          sym_steps to 0xcc; sym_stack_free
          have _hm24 := mul24_cap_toNat hc24_2; rw [Nat.add_comm deallocSN 64]
          forget_hdr24 (rb0.x0 + 0x18#64); forget_dir_shell rb0.x0, pb.idx, hpad_len
          sym_call (dealloc_no_refund_ok m bufPtr (cap * 24) physAvail slotsAvail deallocSN hdealloc)

end LibsignalBinary.Proofs.Cli.SpqrSendDropPb
