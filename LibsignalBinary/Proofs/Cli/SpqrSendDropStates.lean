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
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf
import LibsignalBinary.Proofs.Cli.SpqrSendDropPoly
import LibsignalBinary.Proofs.Spqr.ProtoDropPb

/-!
# `libsignal_cli_ratchet` `States` Drop Glue (`Cli.SpqrSendDropStates`)

Proves `drop_states_fixed_ok` (`dropStatesAtom`, `181i`: `drop_in_place<spqr::v1::chunked::states::States>`,
dispatching over `dropStatesJtAtom` across all 11 `States` variants) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendDropStates

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_comm sepConj_elim_left sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left sepExists_intro sepExists_sepConj_left pers_dup
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.LibsignalSession (ShaCompress)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (
  PolyEncoder PolyDecoder States spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  dropStatesAtom dropStatesJtAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn AuthenticatorOwn PointSliceOwn PolySliceOwn PolyEncoderOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  PolyEncoderTag64Own UnchunkedKeysUnsampledOwn UnchunkedHeaderSentOwn
  UnchunkedEkSentOwn UnchunkedEkSentCt1ReceivedOwn UnchunkedNoHeaderReceivedOwn
  UnchunkedHeaderReceivedOwn UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn
  UnchunkedCt2SentOwn ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn
  ChunkedEkSentCt1ReceivedOwn ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn StatesOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  DeallocOk freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  dropGlueFixedSpec dropGlueFixedSpec_frameX16 dropGlueFixedSpec_frameX30 reaches_with_roData
  cap_ofNat64_eq_zero_iff callee_saved_regs_eq
  patchCsRegs cs_patched cs_step1 cs_call0 cs_call1 join_cs reaches_join_pc reaches_congr_pc
  reaches_open_byteVec reaches_forget_ptsTo reaches_merge_uninit reaches_forget_u64
  reaches_forget_vecHdr24
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf (drop_unchunked_ct1_sent_fixed_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendDropPoly (
  drop_poly_decoder_fixed_ok drop_poly_encoder_fixed_ok drop_poly_encoder_tag64_fixed_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoDropPb (uninit_split2 uninit_split3)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueFixedSpec_frameX16 dropGlueFixedSpec_frameX30

/-! ## 1. Tag-Peek Combinator & Shared Arm Macros -/

private theorem reaches_drop_3rd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B Drop C : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (A ∗ B ∗ C) post) : Reaches onExit pc (A ∗ B ∗ Drop ∗ C) post :=
  Reaches.mono_pre (sepConj_mono_right A (sepConj_mono_right B
    (Entails.trans (Entails.of_eq (sepConj_comm Drop C)) (sepConj_elim_left C Drop)))) hk

private theorem reaches_peek_polyEncoderTag64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (enc : PolyEncoder) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ PolyEncoderTag64Own block p .full enc ∗ Frame)
    (hk : ∀ (tag : BitVec 64) (rest : SepProp), (tag = 0#64 ∨ tag = 1#64) →
      ((ptsToU64 p .full tag ∗ rest) ⊢ PolyEncoderTag64Own block p .full enc) →
      Reaches onExit pc ((ptsToU64 p .full tag ∗ rest) ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; unfold PolyEncoderTag64Own
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun pad1 => ?_
  rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hpure => ?_
  cases hs : enc.s with
  | points pts =>
    dsimp only
    let restOwn : SepProp := ptsToU32 (p + 0x188#64) .full enc.idx ∗ ptsTo (p + 0x18c#64) .full pad1 ∗
      ⌜pts.length = 16⌝ ∗ PointSliceOwn block (p + 8#64) .full pts
    exact Reaches.mono_pre (by dsimp only [restOwn]; sep_perm) (hk 0#64 restOwn (Or.inl rfl) (by
      unfold PolyEncoderTag64Own; rw [hs]; dsimp only
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      exact pure_sepConj_intro_left hpure (by dsimp only [restOwn]; sep_perm)))
  | polys polys =>
    dsimp only
    let restOwn : SepProp := ptsToU32 (p + 0x188#64) .full enc.idx ∗ ptsTo (p + 0x18c#64) .full pad1 ∗
      ⌜polys.length = 16⌝ ∗ PolySliceOwn block (p + 8#64) .full polys
    exact Reaches.mono_pre (by dsimp only [restOwn]; sep_perm) (hk 1#64 restOwn (Or.inr rfl) (by
      unfold PolyEncoderTag64Own; rw [hs]; dsimp only
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      exact pure_sepConj_intro_left hpure (by dsimp only [restOwn]; sep_perm)))

attribute [local irreducible]
  LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own
  PolyEncoderOwn PolyDecoderOwn PolyEncoderTag64Own UnchunkedCt1SentOwn

private abbrev StatesStack (rb0 : MachineRegs) (deallocSN : Nat) : SepProp :=
  ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (rb0.sp - 32#64 + 16#64) .full (leBytes64 rb0.x19) ∗
  ptsToUninit (rb0.sp - 32#64 + 16#64 + 8#64) 8 ∗
  StackBelow (rb0.sp - 32#64) (64 + deallocSN - 32)

private abbrev StatesPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs) (pa sa deallocSN : Nat) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb0.sp (64 + deallocSN) ∗ (ptsToUninit rb0.x0 0x3a0 ∗ m.Heap pa sa)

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
local macro "join_at" nextOff:term "," rbFrame:ident " => " stepTac:tacticSeq : tactic =>
  `(tactic| (
    refine reaches_join_pc (pl.atomAddr dropStatesAtom.id + BitVec.ofNat 64 ($nextOff)) $rbFrame
      (fun _hnext => by $stepTac) (fun _rbJoin _hcsJoin => ?_)
    have _hcsP : CalleeSavedPreserved $rbFrame (patchCsRegs $rbFrame _rbJoin) := cs_patched _hcsJoin
    rw [← callee_saved_regs_eq _hcsJoin]; clear _hcsJoin))

set_option hygiene false in
local macro "forget_u64" p:term "," w:term : tactic =>
  `(tactic| refine reaches_forget_u64 $p $w (by sep_frame; exact Entails.rfl) ?_)
set_option hygiene false in
local macro "forget_pts" p:term "," n:term "," h:term : tactic =>
  `(tactic| refine reaches_forget_ptsTo $p $n (by sep_frame; exact Entails.rfl) $h ?_)
set_option hygiene false in
local macro "merge_uninit" p:term "," m:term "," n:term : tactic =>
  `(tactic| refine reaches_merge_uninit $p $m $n (by omega) (by sep_frame; exact Entails.rfl) ?_)
set_option hygiene false in
local macro "forget_hdr24" p:term : tactic =>
  `(tactic| refine reaches_forget_vecHdr24 $p _ _ _ (by sep_frame; exact Entails.rfl) ?_)

set_option hygiene false in
local macro "step_inline_vec" rbFrame:ident "," elemPtr:term "," vecVal:term ","
    cbzOff:num "," callOff:num "," nextOff:num : tactic =>
  `(tactic| join_at $nextOff, $rbFrame =>
    refine reaches_open_byteVec $elemPtr ($vecVal) (by sep_frame; exact Entails.rfl)
      fun cap_iv buf_iv hlen_iv hcap_iv _ _ => ?_
    sym_steps to $cbzOff; sym_branch hcbz_v
    · rcases (cap_ofNat64_eq_zero_iff hcap_iv).mp hcbz_v with rfl; simp only [ite_true]
      forget_hdr24 $elemPtr; close_join_nocall $rbFrame, _hnext
    · have hc_ne : cap_iv ≠ 0 := fun h0 => by subst h0; simp at hcbz_v
      simp only [hc_ne, ite_false]; forget_pts buf_iv, ($vecVal).length, rfl
      merge_uninit buf_iv, ($vecVal).length, (cap_iv - ($vecVal).length)
      rw [show ($vecVal).length + (cap_iv - ($vecVal).length) = cap_iv by omega]
      have _hv := hpl.no_veneers dropStatesAtom.id $callOff
      sym_steps to $callOff
      sym_call (dealloc_no_refund_ok m buf_iv cap_iv physAvail slotsAvail deallocSN hdealloc)
      (try sym_steps to $nextOff); forget_hdr24 $elemPtr; close_join_call $rbFrame, hcs, _hnext)

set_option hygiene false in
local macro "step_states_jt" armOff:num : tactic =>
  `(tactic| (
    refine reaches_with_roData (by rw [pers_dup ctx]; sep_perm) hcode hro (fun _ _ _ => ?_)
    sym_steps 14
    refine reaches_congr_pc (pc' := pl.atomAddr dropStatesAtom.id + BitVec.ofNat 64 $armOff)
      (by try rw [BitVec.add_assoc]; rfl) ?_
    refine reaches_drop_3rd ?_))

set_option hygiene false in
local macro "states_arm_intro" : tactic =>
  `(tactic| (
    unfold StatesPost; dsimp only [StatesStack]
    let rbFrame : MachineRegs := { rb0 with x19 := rb0.x0, x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 }
    have hcsF : CalleeSavedPreserved rbFrame rbCur := hcs0
    have _hcs0P : CalleeSavedPreserved rbFrame (patchCsRegs rbFrame rbCur) := cs_patched hcsF
    rw [← callee_saved_regs_eq hcsF]; clear hcs0 hcsF))

/-! ## 2. Per-Arm Continuation Helpers (`0x44`, `0x138`, `0x90`, `0x1e4`, `0x254`, `0x1ac`, `0x230`) -/

section StatesArms
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl) (rb0 rbCur : MachineRegs) (physAvail slotsAvail deallocSN : Nat)
  (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 32 ≤ rb0.sp.toNat)
  (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
  (hcode : ctx ⊢ CodeAtomLoaded dropStatesAtom pl) (hdealloc : DeallocOk pl ctx m deallocSN)
  (hcs0 : CalleeSavedPreserved { rb0 with x19 := rb0.x0, x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 } rbCur)
include hsp0 hsp_bound hpl hctx hcode hdealloc hcs0

set_option maxHeartbeats 300000 in
private theorem finish_states_enc_4vec (enc : PolyEncoder) (v0 v1 v2 v3 : List (BitVec 8)) (epoch : BitVec 64) :
    Reaches onExit (pl.atomAddr dropStatesAtom.id + 0x44#64)
      (ctx ∗ regsOwn rbCur ∗ StatesStack rb0 deallocSN ∗ ptsToUninit rb0.x0 8 ∗
        PolyEncoderOwn m.Block (rb0.x0 + 8#64) .full enc ∗
        SpqrByteVecOwn m.Block (rb0.x0 + 0x198#64) .full v0 ∗
        SpqrByteVecOwn m.Block ((rb0.x0 + 0x198#64) + 24#64) .full v1 ∗
        SpqrByteVecOwn m.Block ((rb0.x0 + 0x198#64) + 0x30#64) .full v2 ∗
        SpqrByteVecOwn m.Block ((rb0.x0 + 0x198#64) + 0x48#64) .full v3 ∗
        ptsToU64 ((rb0.x0 + 0x198#64) + 0x60#64) .full epoch ∗
        ptsToUninit (rb0.x0 + 0x200#64) 416 ∗ m.Heap physAvail slotsAvail)
      (StatesPost m rb0 physAvail slotsAvail deallocSN) := by
  states_arm_intro; have _hv2c4 := hpl.no_veneers dropStatesAtom.id 0x2c4
  have ha198 : (rb0.x0 + 8#64) + BitVec.ofNat 64 0x190 = rb0.x0 + 0x198#64 := by rw [BitVec.add_assoc]; rfl
  rw [show (0x3a0 : Nat) = 8 + 0x1f8 + 416 from rfl, uninit_split3 rb0.x0 8 0x1f8 416,
    show (0x1f8 : Nat) = 0x190 + 104 from rfl, uninit_split2 (rb0.x0 + 8#64) 0x190 104, ha198]
  forget_u64 ((rb0.x0 + 0x198#64) + 0x60#64), epoch
  step_inline_vec rbFrame, (rb0.x0 + 0x198#64), v0, 0x48, 0x54, 0x58
  step_inline_vec rbFrame, ((rb0.x0 + 0x198#64) + 24#64), v1, 0x5c, 0x68, 0x6c
  step_inline_vec rbFrame, ((rb0.x0 + 0x198#64) + 0x30#64), v2, 0x70, 0x7c, 0x80
  step_inline_vec rbFrame, ((rb0.x0 + 0x198#64) + 0x48#64), v3, 0x84, 0x2b4, 0x2b8
  merge_uninit (rb0.x0 + 0x198#64), 24, 24; merge_uninit (rb0.x0 + 0x198#64), 48, 24
  merge_uninit (rb0.x0 + 0x198#64), 72, 24; merge_uninit (rb0.x0 + 0x198#64), 96, 8
  sym_steps to 0x2c4; sym_stack_free
  sym_call (drop_poly_encoder_fixed_ok m (rb0.x0 + 8#64) enc physAvail slotsAvail deallocSN hpl hctx hdealloc)

set_option maxHeartbeats 300000 in
private theorem finish_states_hdr_sent (enc : PolyEncoder) (dec : PolyDecoder)
    (v0 v1 v2 : List (BitVec 8)) (epoch : BitVec 64) :
    Reaches onExit (pl.atomAddr dropStatesAtom.id + 0x138#64)
      (ctx ∗ regsOwn rbCur ∗ StatesStack rb0 deallocSN ∗ ptsToUninit rb0.x0 8 ∗
        PolyEncoderOwn m.Block (rb0.x0 + 8#64) .full enc ∗
        SpqrByteVecOwn m.Block (rb0.x0 + 0x198#64) .full v0 ∗
        SpqrByteVecOwn m.Block ((rb0.x0 + 0x198#64) + 24#64) .full v1 ∗
        SpqrByteVecOwn m.Block ((rb0.x0 + 0x198#64) + 0x30#64) .full v2 ∗
        ptsToU64 ((rb0.x0 + 0x198#64) + 0x48#64) .full epoch ∗
        PolyDecoderOwn m.Block (rb0.x0 + 0x1e8#64) .full dec ∗
        ptsToUninit (rb0.x0 + 0x378#64) 40 ∗ m.Heap physAvail slotsAvail)
      (StatesPost m rb0 physAvail slotsAvail deallocSN) := by
  states_arm_intro; have _hv178 := hpl.no_veneers dropStatesAtom.id 0x178
  have _hv188 := hpl.no_veneers dropStatesAtom.id 0x188
  rw [show (0x3a0 : Nat) = 8 + 0x190 + 0x208 from rfl, uninit_split3 rb0.x0 8 0x190 0x208,
    show (0x208 : Nat) = 80 + 0x190 + 40 from rfl,
    uninit_split3 (rb0.x0 + BitVec.ofNat 64 (8 + 0x190)) 80 0x190 40]
  forget_u64 ((rb0.x0 + 0x198#64) + 0x48#64), epoch
  step_inline_vec rbFrame, (rb0.x0 + 0x198#64), v0, 0x13c, 0x148, 0x14c
  step_inline_vec rbFrame, ((rb0.x0 + 0x198#64) + 24#64), v1, 0x150, 0x15c, 0x160
  step_inline_vec rbFrame, ((rb0.x0 + 0x198#64) + 0x30#64), v2, 0x164, 0x170, 0x174
  merge_uninit (rb0.x0 + 0x198#64), 24, 24; merge_uninit (rb0.x0 + 0x198#64), 48, 24
  merge_uninit (rb0.x0 + 0x198#64), 72, 8; sym_steps to 0x178
  sym_call (drop_poly_encoder_fixed_ok m (rb0.x0 + 8#64) enc physAvail slotsAvail deallocSN hpl hctx hdealloc)
  sym_steps to 0x188; sym_stack_free
  rw [show (rb0.x0 + 0x198#64) + BitVec.ofNat 64 80 = rb0.x0 + 0x1e8#64 by rw [BitVec.add_assoc]; rfl,
      show (rb0.x0 + 0x198#64) + BitVec.ofNat 64 (80 + 0x190) = rb0.x0 + 0x378#64 by rw [BitVec.add_assoc]; rfl]
  sym_call (drop_poly_decoder_fixed_ok m (rb0.x0 + 0x1e8#64) dec physAvail slotsAvail deallocSN hpl hctx hdealloc)

set_option maxHeartbeats 300000 in
private theorem finish_states_ek_sent_ct1 (dec : PolyDecoder) (v0 v1 v2 v3 : List (BitVec 8)) (epoch : BitVec 64) :
    Reaches onExit (pl.atomAddr dropStatesAtom.id + 0x90#64)
      (ctx ∗ regsOwn rbCur ∗ StatesStack rb0 deallocSN ∗ ptsToUninit rb0.x0 8 ∗
        SpqrByteVecOwn m.Block (rb0.x0 + 8#64) .full v0 ∗
        SpqrByteVecOwn m.Block ((rb0.x0 + 8#64) + 24#64) .full v1 ∗
        SpqrByteVecOwn m.Block ((rb0.x0 + 8#64) + 0x30#64) .full v2 ∗
        SpqrByteVecOwn m.Block ((rb0.x0 + 8#64) + 0x48#64) .full v3 ∗
        ptsToU64 ((rb0.x0 + 8#64) + 0x60#64) .full epoch ∗
        PolyDecoderOwn m.Block (rb0.x0 + 0x70#64) .full dec ∗
        ptsToUninit (rb0.x0 + 0x200#64) 416 ∗ m.Heap physAvail slotsAvail)
      (StatesPost m rb0 physAvail slotsAvail deallocSN) := by
  states_arm_intro; have _hvec := hpl.no_veneers dropStatesAtom.id 0xec
  rw [show (0x3a0 : Nat) = 112 + 0x190 + 416 from rfl, uninit_split3 rb0.x0 112 0x190 416]
  forget_u64 ((rb0.x0 + 8#64) + 0x60#64), epoch
  step_inline_vec rbFrame, (rb0.x0 + 8#64), v0, 0x94, 0xa0, 0xa4
  step_inline_vec rbFrame, ((rb0.x0 + 8#64) + 24#64), v1, 0xa8, 0xb4, 0xb8
  step_inline_vec rbFrame, ((rb0.x0 + 8#64) + 0x30#64), v2, 0xbc, 0xc8, 0xcc
  step_inline_vec rbFrame, ((rb0.x0 + 8#64) + 0x48#64), v3, 0xd0, 0xdc, 0xe0
  merge_uninit (rb0.x0 + 8#64), 24, 24; merge_uninit (rb0.x0 + 8#64), 48, 24
  merge_uninit (rb0.x0 + 8#64), 72, 24; merge_uninit (rb0.x0 + 8#64), 96, 8; merge_uninit rb0.x0, 8, 104
  sym_steps to 0xec; sym_stack_free
  sym_call (drop_poly_decoder_fixed_ok m (rb0.x0 + 0x70#64) dec physAvail slotsAvail deallocSN hpl hctx hdealloc)

set_option maxHeartbeats 300000 in
private theorem finish_states_hdr_recv (dec : PolyDecoder) (v0 v1 v2 : List (BitVec 8)) (epoch : BitVec 64) :
    Reaches onExit (pl.atomAddr dropStatesAtom.id + 0x1e4#64)
      (ctx ∗ regsOwn rbCur ∗ StatesStack rb0 deallocSN ∗ ptsToUninit rb0.x0 8 ∗
        SpqrByteVecOwn m.Block (rb0.x0 + 8#64) .full v0 ∗
        SpqrByteVecOwn m.Block ((rb0.x0 + 8#64) + 24#64) .full v1 ∗
        SpqrByteVecOwn m.Block ((rb0.x0 + 8#64) + 0x30#64) .full v2 ∗
        ptsToU64 ((rb0.x0 + 8#64) + 0x48#64) .full epoch ∗
        PolyDecoderOwn m.Block (rb0.x0 + 0x58#64) .full dec ∗
        ptsToUninit (rb0.x0 + 0x1e8#64) 440 ∗ m.Heap physAvail slotsAvail)
      (StatesPost m rb0 physAvail slotsAvail deallocSN) := by
  states_arm_intro; have _hv22c := hpl.no_veneers dropStatesAtom.id 0x22c
  rw [show (0x3a0 : Nat) = 88 + 0x190 + 440 from rfl, uninit_split3 rb0.x0 88 0x190 440]
  forget_u64 ((rb0.x0 + 8#64) + 0x48#64), epoch
  step_inline_vec rbFrame, (rb0.x0 + 8#64), v0, 0x1e8, 0x1f4, 0x1f8
  step_inline_vec rbFrame, ((rb0.x0 + 8#64) + 24#64), v1, 0x1fc, 0x208, 0x20c
  step_inline_vec rbFrame, ((rb0.x0 + 8#64) + 0x30#64), v2, 0x210, 0x21c, 0x220
  merge_uninit (rb0.x0 + 8#64), 24, 24; merge_uninit (rb0.x0 + 8#64), 48, 24
  merge_uninit (rb0.x0 + 8#64), 72, 8; merge_uninit rb0.x0, 8, 80
  sym_steps to 0x22c; sym_stack_free
  sym_call (drop_poly_decoder_fixed_ok m (rb0.x0 + 0x58#64) dec physAvail slotsAvail deallocSN hpl hctx hdealloc)

set_option maxHeartbeats 350000 in
private theorem finish_states_ek_recv_ct1 (enc : PolyEncoder) (v0 v1 v2 v3 v4 : List (BitVec 8)) (epoch : BitVec 64) :
    Reaches onExit (pl.atomAddr dropStatesAtom.id + 0x254#64)
      (ctx ∗ regsOwn rbCur ∗ StatesStack rb0 deallocSN ∗ ptsToUninit rb0.x0 8 ∗
        PolyEncoderOwn m.Block (rb0.x0 + 8#64) .full enc ∗
        SpqrByteVecOwn m.Block (rb0.x0 + 0x198#64) .full v0 ∗
        SpqrByteVecOwn m.Block ((rb0.x0 + 0x198#64) + 24#64) .full v1 ∗
        SpqrByteVecOwn m.Block ((rb0.x0 + 0x198#64) + 0x30#64) .full v2 ∗
        SpqrByteVecOwn m.Block ((rb0.x0 + 0x198#64) + 0x48#64) .full v3 ∗
        SpqrByteVecOwn m.Block ((rb0.x0 + 0x198#64) + 0x60#64) .full v4 ∗
        ptsToU64 ((rb0.x0 + 0x198#64) + 0x78#64) .full epoch ∗
        ptsToUninit (rb0.x0 + 0x218#64) 392 ∗ m.Heap physAvail slotsAvail)
      (StatesPost m rb0 physAvail slotsAvail deallocSN) := by
  states_arm_intro; have _hv2c4 := hpl.no_veneers dropStatesAtom.id 0x2c4
  have ha198 : (rb0.x0 + 8#64) + BitVec.ofNat 64 0x190 = rb0.x0 + 0x198#64 := by rw [BitVec.add_assoc]; rfl
  rw [show (0x3a0 : Nat) = 8 + 0x210 + 392 from rfl, uninit_split3 rb0.x0 8 0x210 392,
    show (0x210 : Nat) = 0x190 + 128 from rfl, uninit_split2 (rb0.x0 + 8#64) 0x190 128, ha198]
  forget_u64 ((rb0.x0 + 0x198#64) + 0x78#64), epoch
  step_inline_vec rbFrame, (rb0.x0 + 0x198#64), v0, 0x258, 0x264, 0x268
  step_inline_vec rbFrame, ((rb0.x0 + 0x198#64) + 24#64), v1, 0x26c, 0x278, 0x27c
  step_inline_vec rbFrame, ((rb0.x0 + 0x198#64) + 0x30#64), v2, 0x280, 0x28c, 0x290
  step_inline_vec rbFrame, ((rb0.x0 + 0x198#64) + 0x48#64), v3, 0x294, 0x2a0, 0x2a4
  step_inline_vec rbFrame, ((rb0.x0 + 0x198#64) + 0x60#64), v4, 0x2a8, 0x2b4, 0x2b8
  merge_uninit (rb0.x0 + 0x198#64), 24, 24; merge_uninit (rb0.x0 + 0x198#64), 48, 24
  merge_uninit (rb0.x0 + 0x198#64), 72, 24; merge_uninit (rb0.x0 + 0x198#64), 96, 24
  merge_uninit (rb0.x0 + 0x198#64), 120, 8; sym_steps to 0x2c4; sym_stack_free
  sym_call (drop_poly_encoder_fixed_ok m (rb0.x0 + 8#64) enc physAvail slotsAvail deallocSN hpl hctx hdealloc)

private theorem finish_states_no_hdr_recv (dec : PolyDecoder) (v0 v1 : List (BitVec 8)) (epoch : BitVec 64) :
    Reaches onExit (pl.atomAddr dropStatesAtom.id + 0x1ac#64)
      (ctx ∗ regsOwn rbCur ∗ StatesStack rb0 deallocSN ∗ ptsToUninit rb0.x0 8 ∗
        SpqrByteVecOwn m.Block (rb0.x0 + 8#64) .full v0 ∗
        SpqrByteVecOwn m.Block ((rb0.x0 + 8#64) + 24#64) .full v1 ∗
        ptsToU64 ((rb0.x0 + 8#64) + 0x30#64) .full epoch ∗
        PolyDecoderOwn m.Block (rb0.x0 + 0x40#64) .full dec ∗
        ptsToUninit (rb0.x0 + 0x1d0#64) 464 ∗ m.Heap physAvail slotsAvail)
      (StatesPost m rb0 physAvail slotsAvail deallocSN) := by
  states_arm_intro; have _hv1e0 := hpl.no_veneers dropStatesAtom.id 0x1e0
  rw [show (0x3a0 : Nat) = 64 + 0x190 + 464 from rfl, uninit_split3 rb0.x0 64 0x190 464]
  forget_u64 ((rb0.x0 + 8#64) + 0x30#64), epoch
  step_inline_vec rbFrame, (rb0.x0 + 8#64), v0, 0x1b0, 0x1bc, 0x1c0
  step_inline_vec rbFrame, ((rb0.x0 + 8#64) + 24#64), v1, 0x1c4, 0x1d0, 0x1d4
  merge_uninit (rb0.x0 + 8#64), 24, 24; merge_uninit (rb0.x0 + 8#64), 48, 8; merge_uninit rb0.x0, 8, 56
  sym_steps to 0x1e0; sym_stack_free
  sym_call (drop_poly_decoder_fixed_ok m (rb0.x0 + 0x40#64) dec physAvail slotsAvail deallocSN hpl hctx hdealloc)

private theorem finish_states_ct2_sampled (enc : PolyEncoder) (v0 v1 : List (BitVec 8)) (epoch : BitVec 64) :
    Reaches onExit (pl.atomAddr dropStatesAtom.id + 0x230#64)
      (ctx ∗ regsOwn rbCur ∗ StatesStack rb0 deallocSN ∗ ptsToUninit rb0.x0 8 ∗
        PolyEncoderOwn m.Block (rb0.x0 + 8#64) .full enc ∗
        SpqrByteVecOwn m.Block (rb0.x0 + 0x198#64) .full v0 ∗
        SpqrByteVecOwn m.Block ((rb0.x0 + 0x198#64) + 24#64) .full v1 ∗
        ptsToU64 ((rb0.x0 + 0x198#64) + 0x30#64) .full epoch ∗
        ptsToUninit (rb0.x0 + 0x1d0#64) 464 ∗ m.Heap physAvail slotsAvail)
      (StatesPost m rb0 physAvail slotsAvail deallocSN) := by
  states_arm_intro; have _hv2c4 := hpl.no_veneers dropStatesAtom.id 0x2c4
  have ha198 : (rb0.x0 + 8#64) + BitVec.ofNat 64 0x190 = rb0.x0 + 0x198#64 := by rw [BitVec.add_assoc]; rfl
  rw [show (0x3a0 : Nat) = 8 + 0x1c8 + 464 from rfl, uninit_split3 rb0.x0 8 0x1c8 464,
    show (0x1c8 : Nat) = 0x190 + 56 from rfl, uninit_split2 (rb0.x0 + 8#64) 0x190 56, ha198]
  forget_u64 ((rb0.x0 + 0x198#64) + 0x30#64), epoch
  step_inline_vec rbFrame, (rb0.x0 + 0x198#64), v0, 0x234, 0x240, 0x244
  step_inline_vec rbFrame, ((rb0.x0 + 0x198#64) + 24#64), v1, 0x248, 0x2b4, 0x2b8
  merge_uninit (rb0.x0 + 0x198#64), 24, 24; merge_uninit (rb0.x0 + 0x198#64), 48, 8
  sym_steps to 0x2c4; sym_stack_free
  sym_call (drop_poly_encoder_fixed_ok m (rb0.x0 + 8#64) enc physAvail slotsAvail deallocSN hpl hctx hdealloc)

end StatesArms

/-! ## 3. `drop_in_place<spqr::v1::chunked::states::States>` (`dropStatesAtom`, `181i`) -/

set_option maxHeartbeats 400000 in
/-- Fixed-budget `AbiCallOk` contract for `drop_glue<spqr::v1::chunked::states::States>` (`0x3a0` B). -/
theorem drop_states_fixed_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F)) (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropStatesAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x3a0
        (StatesOwn m.Block ptr .full st) physAvail slotsAvail (64 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropStatesAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded dropStatesJtAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have _hvf4 := hpl.no_veneers dropStatesAtom.id 0xf4
  have _hv104 := hpl.no_veneers dropStatesAtom.id 0x104
  have _hv134 := hpl.no_veneers dropStatesAtom.id 0x134
  have _hv190 := hpl.no_veneers dropStatesAtom.id 0x190
  have _hv198 := hpl.no_veneers dropStatesAtom.id 0x198
  have _hv1a8 := hpl.no_veneers dropStatesAtom.id 0x1a8
  have _hv1e0 := hpl.no_veneers dropStatesAtom.id 0x1e0
  have _hv2c4 := hpl.no_veneers dropStatesAtom.id 0x2c4
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [dropGlueFixedSpec]; sym_open_inv as ⟨hx0⟩; subst hx0
  sym_stack_alloc 32; sym_steps to 0x0c
  let rbFrame : MachineRegs := { rb0 with x19 := rb0.x0, x29 := rb0.sp - 32#64, sp := rb0.sp - 32#64 }
  cases st with
  | keysUnsampled s =>
    dsimp only [StatesOwn, UnchunkedKeysUnsampledOwn, AuthenticatorOwn]; sym_open_inv
    rw [show (0x3a0 : Nat) = 8 + 56 + 864 from rfl, uninit_split3 rb0.x0 8 56 864]
    step_states_jt 0x108; forget_u64 rb0.x0, 2#64
    forget_u64 ((rb0.x0 + 8#64) + 0x30#64), s.uc.epoch
    forget_pts (rb0.x0 + 0x40#64), 864, ‹tail.length = 864›
    step_inline_vec rbFrame, (rb0.x0 + 8#64), s.uc.auth.rootKey, 0x10c, 0x118, 0x11c
    refine reaches_open_byteVec ((rb0.x0 + 8#64) + 24#64) s.uc.auth.macKey
      (by sep_frame; exact Entails.rfl) fun cap_mk buf_mk hlen_mk hcap_mk _ _ => ?_
    sym_steps to 0x120; sym_branch hcbz_mk
    · rcases (cap_ofNat64_eq_zero_iff hcap_mk).mp hcbz_mk with rfl; simp only [ite_true]
      sym_steps to 0x2d0; sym_stack_free; forget_hdr24 ((rb0.x0 + 8#64) + 24#64)
      merge_uninit (rb0.x0 + 8#64), 24, 24; merge_uninit (rb0.x0 + 8#64), 48, 8; sym_ret
    · have hc_ne : cap_mk ≠ 0 := fun h0 => by subst h0; simp at hcbz_mk
      simp only [hc_ne, ite_false]; forget_pts buf_mk, s.uc.auth.macKey.length, rfl
      merge_uninit buf_mk, s.uc.auth.macKey.length, (cap_mk - s.uc.auth.macKey.length)
      rw [show s.uc.auth.macKey.length + (cap_mk - s.uc.auth.macKey.length) = cap_mk by omega]
      sym_steps to 0x134; sym_stack_free; forget_hdr24 ((rb0.x0 + 8#64) + 24#64)
      merge_uninit (rb0.x0 + 8#64), 24, 24; merge_uninit (rb0.x0 + 8#64), 48, 8
      sym_call (dealloc_no_refund_ok m buf_mk cap_mk physAvail slotsAvail deallocSN hdealloc)
  | keysSampled s =>
    dsimp only [StatesOwn, UnchunkedHeaderSentOwn, AuthenticatorOwn]; sym_open_inv
    step_states_jt 0x44; forget_u64 rb0.x0, 3#64
    forget_pts (rb0.x0 + 0x200#64), 416, ‹tail.length = 416›; sym_bind_regs rbCur
    exact Reaches.mono_pre (by dsimp only [StatesStack]; sep_frame)
      (finish_states_enc_4vec m rb0 rbCur physAvail slotsAvail deallocSN hsp0 hsp_bound hpl hctx hcode hdealloc
        {} s.sending_hdr s.uc.auth.rootKey s.uc.auth.macKey s.uc.ek s.uc.dk s.uc.epoch)
  | headerSent s =>
    dsimp only [StatesOwn, ChunkedHeaderSentOwn, UnchunkedEkSentOwn, AuthenticatorOwn]; sym_open_inv
    rw [show (rb0.x0 + 8#64) + 0x190#64 = rb0.x0 + 0x198#64 by rw [BitVec.add_assoc]; rfl,
        show (rb0.x0 + 8#64) + 0x1e0#64 = rb0.x0 + 0x1e8#64 by rw [BitVec.add_assoc]; rfl]
    step_states_jt 0x138; forget_u64 rb0.x0, 4#64
    forget_pts (rb0.x0 + 0x378#64), 40, ‹tail.length = 40›; sym_bind_regs rbCur
    exact Reaches.mono_pre (by dsimp only [StatesStack]; sep_frame)
      (finish_states_hdr_sent m rb0 rbCur physAvail slotsAvail deallocSN hsp0 hsp_bound hpl hctx hcode hdealloc
        {} s.sending_ek s.receiving_ct1 s.uc.auth.rootKey s.uc.auth.macKey s.uc.dk s.uc.epoch)
  | ct1Received s =>
    dsimp only [StatesOwn, ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, AuthenticatorOwn]; sym_open_inv
    rw [show (rb0.x0 + 8#64) + 0x190#64 = rb0.x0 + 0x198#64 by rw [BitVec.add_assoc]; rfl]
    step_states_jt 0x44; forget_u64 rb0.x0, 5#64
    forget_pts (rb0.x0 + 0x200#64), 416, ‹tail.length = 416›; sym_bind_regs rbCur
    exact Reaches.mono_pre (by dsimp only [StatesStack]; sep_frame)
      (finish_states_enc_4vec m rb0 rbCur physAvail slotsAvail deallocSN hsp0 hsp_bound hpl hctx hcode hdealloc
        {} s.sending_ek s.uc.auth.rootKey s.uc.auth.macKey s.uc.dk s.uc.ct1 s.uc.epoch)
  | ekSentCt1Received s =>
    dsimp only [StatesOwn, ChunkedEkSentCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, AuthenticatorOwn]; sym_open_inv
    rw [show (rb0.x0 + 8#64) + 0x68#64 = rb0.x0 + 0x70#64 by rw [BitVec.add_assoc]; rfl]
    step_states_jt 0x90; forget_u64 rb0.x0, 6#64
    forget_pts (rb0.x0 + 0x200#64), 416, ‹tail.length = 416›; sym_bind_regs rbCur
    exact Reaches.mono_pre (by dsimp only [StatesStack]; sep_frame)
      (finish_states_ek_sent_ct1 m rb0 rbCur physAvail slotsAvail deallocSN hsp0 hsp_bound hpl hctx hcode hdealloc
        {} s.receiving_ct2 s.uc.auth.rootKey s.uc.auth.macKey s.uc.dk s.uc.ct1 s.uc.epoch)
  | noHeaderReceived s =>
    dsimp only [StatesOwn, UnchunkedNoHeaderReceivedOwn, AuthenticatorOwn]; sym_open_inv
    step_states_jt 0x1ac; forget_u64 rb0.x0, 7#64
    forget_pts (rb0.x0 + 0x1d0#64), 464, ‹tail.length = 464›; sym_bind_regs rbCur
    exact Reaches.mono_pre (by dsimp only [StatesStack]; sep_frame)
      (finish_states_no_hdr_recv m rb0 rbCur physAvail slotsAvail deallocSN hsp0 hsp_bound hpl hctx hcode hdealloc
        {} s.receiving_hdr s.uc.auth.rootKey s.uc.auth.macKey s.uc.epoch)
  | headerReceived s =>
    dsimp only [StatesOwn, UnchunkedHeaderReceivedOwn, AuthenticatorOwn]; sym_open_inv
    step_states_jt 0x1e4; forget_u64 rb0.x0, 8#64
    forget_pts (rb0.x0 + 0x1e8#64), 440, ‹tail.length = 440›; sym_bind_regs rbCur
    exact Reaches.mono_pre (by dsimp only [StatesStack]; sep_frame)
      (finish_states_hdr_recv m rb0 rbCur physAvail slotsAvail deallocSN hsp0 hsp_bound hpl hctx hcode hdealloc
        {} s.receiving_ek s.uc.auth.rootKey s.uc.auth.macKey s.uc.hdr s.uc.epoch)
  | ct1Sampled s =>
    dsimp only [StatesOwn]; sym_open_inv
    rw [show (0x3a0 : Nat) = 0x190 + 0x80 + 0x190 from rfl, uninit_split3 rb0.x0 0x190 0x80 0x190]
    join_at 0x18c, rbFrame =>
      refine reaches_peek_polyEncoderTag64 rb0.x0 s.sending_ct1
        (by sep_frame; exact Entails.rfl) fun tag restOwn htag hrepack => ?_
      rcases htag with rfl | rfl <;>
        (step_states_jt 0x18c
         refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl :
           _ ⊢ (ptsToU64 rb0.x0 .full _ ∗ restOwn) ∗ _) (sepConj_mono_left _ hrepack)) ?_
         close_join_nocall rbFrame, _hnext)
    sym_steps to 0x190
    sym_call (drop_unchunked_ct1_sent_fixed_ok m (rb0.x0 + 0x190#64) s.uc physAvail slotsAvail deallocSN hpl hctx hdealloc)
    sym_steps to 0x198
    sym_call (drop_poly_encoder_tag64_fixed_ok m rb0.x0 s.sending_ct1 physAvail slotsAvail deallocSN hpl hctx hdealloc)
    sym_steps to 0x1a8; sym_stack_free
    sym_call (drop_poly_decoder_fixed_ok m (rb0.x0 + 0x210#64) s.receiving_ek physAvail slotsAvail deallocSN hpl hctx hdealloc)
  | ekReceivedCt1Sampled s =>
    dsimp only [StatesOwn, ChunkedEkReceivedCt1SampledOwn, UnchunkedCt1SentEkReceivedOwn, AuthenticatorOwn]; sym_open_inv
    rw [show (rb0.x0 + 8#64) + 0x190#64 = rb0.x0 + 0x198#64 by rw [BitVec.add_assoc]; rfl]
    step_states_jt 0x254; forget_u64 rb0.x0, 10#64
    forget_pts (rb0.x0 + 0x218#64), 392, ‹tail.length = 392›; sym_bind_regs rbCur
    exact Reaches.mono_pre (by dsimp only [StatesStack]; sep_frame)
      (finish_states_ek_recv_ct1 m rb0 rbCur physAvail slotsAvail deallocSN hsp0 hsp_bound hpl hctx hcode hdealloc
        {} s.sending_ct1 s.uc.auth.rootKey s.uc.auth.macKey s.uc.es s.uc.ek s.uc.ct1 s.uc.epoch)
  | ct1Acknowledged s =>
    dsimp only [StatesOwn]; sym_open_inv
    rw [show (0x3a0 : Nat) = 136 + 0x190 + 392 from rfl, uninit_split3 rb0.x0 136 0x190 392]
    step_states_jt 0xf0; forget_u64 rb0.x0, 11#64
    forget_pts (rb0.x0 + 0x218#64), 392, ‹tail.length = 392›
    sym_steps to 0xf4
    sym_call (drop_unchunked_ct1_sent_fixed_ok m (rb0.x0 + 8#64) s.uc physAvail slotsAvail deallocSN hpl hctx hdealloc)
    merge_uninit rb0.x0, 8, 128; sym_steps to 0x104; sym_stack_free
    sym_call (drop_poly_decoder_fixed_ok m (rb0.x0 + 0x88#64) s.receiving_ek physAvail slotsAvail deallocSN hpl hctx hdealloc)
  | ct2Sampled s =>
    dsimp only [StatesOwn, ChunkedCt2SampledOwn, UnchunkedCt2SentOwn, AuthenticatorOwn]; sym_open_inv
    rw [show (rb0.x0 + 8#64) + 0x190#64 = rb0.x0 + 0x198#64 by rw [BitVec.add_assoc]; rfl]
    sym_steps to 0x230; forget_u64 rb0.x0, 12#64
    forget_pts (rb0.x0 + 0x1d0#64), 464, ‹tail.length = 464›; sym_bind_regs rbCur
    exact Reaches.mono_pre (by dsimp only [StatesStack]; sep_frame)
      (finish_states_ct2_sampled m rb0 rbCur physAvail slotsAvail deallocSN hsp0 hsp_bound hpl hctx hcode hdealloc
        {} s.sending_ct2 s.uc.auth.rootKey s.uc.auth.macKey s.uc.epoch)

end LibsignalBinary.Proofs.Cli.SpqrSendDropStates
