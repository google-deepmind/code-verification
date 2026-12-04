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
public import LibsignalBinary.Proofs.Cli.SpqrSendStateDropBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf

/-!
# Shared `OptPolyDecoderPBOwn` In-Place Drop Loops (`Cli.SpqrSendStateDropDec`)

Proves the 6 `Option<pqrpb::PolynomialDecoder>` drop loops (`0x1aa0`, `0x1af4`, `0x1b98`, `0x1bf4`,
`0x1ca4`, `0x1d38` -> `0x1d7c` / `0x11fc`) inside `spqrSendCoinsAtom` for `send_drop_state_18bc_ok`
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendStateDropDec

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt
  pers_dup sepConj_elim_right sepConj_mono_left ptsToUninit_add
  sepExists_intro pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (PolynomialDecoder pbToProtoPolyDecoder)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own RustVecU8SliceOwn vecNoneNicheWord
)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  spqrSendCoinsAtom CliSpqrSendPlacement
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn ProtoPolyDecoderOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  OptPolyDecoderPBOwn PolynomialDecoderPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  DeallocOk freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  cap_ofNat64_eq_zero_iff ofNat64_add_k_ne_zero ofNat64_sub_one
  callee_saved_regs_eq regs_with_sp
  reaches_bind_framed reaches_open_byteVec reaches_forget_ptsTo reaches_merge_uninit
  reaches_forget_vecHdr24
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf (
  regs_with_sp_x19_to_x22 CsAboveX22 cs22_step cs22_call
  reaches_open_niche reaches_open_nestedVec reaches_forget_niche_tail
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateDropBase (
  DropRegsInv dropRegsInv_of_step dropRegsInv_of_cs22
  InnerDropPost11fc close_at_11fc reach_1d7c_dealloc reaches_merge_uninit_at
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

attribute [local irreducible] RustVecU8Own

@[local simp] private theorem add8_add_neg8 (p : BitVec 64) :
    (p + 8#64) + 0xfffffffffffffff8#64 = p := by bv_omega

@[local simp] private theorem add8_sub_8 (p : BitVec 64) :
    (p + 8#64) - 8#64 = p := by bv_omega

set_option maxRecDepth 100000

/-! ## 1. Uninit Reclamation & First-Order Loop Postcondition Closers -/

theorem merge_dec_mid (sp : BitVec 64) (preSz decOff postOff postSz : Nat)
    (hdec : 0x12e0 + preSz = decOff := by decide)
    (hpost : decOff + 0x28 = postOff := by decide)
    (hsum : preSz + 0x28 + postSz = 0xe0 := by decide) :
    (ptsToUninit (sp + BitVec.ofNat 64 decOff) 0x28 ∗
      ptsToUninit (sp + 0x12e0#64) preSz ∗
      ptsToUninit (sp + BitVec.ofNat 64 postOff) postSz) ⊢
    ptsToUninit (sp + 0x12e0#64) 0xe0 := by
  have ha1 : (sp + 0x12e0#64) + BitVec.ofNat 64 preSz = sp + BitVec.ofNat 64 decOff := by
    rw [BitVec.add_assoc]
    apply congrArg (sp + ·)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have ha2 : (sp + 0x12e0#64) + BitVec.ofNat 64 (preSz + 0x28) = sp + BitVec.ofNat 64 postOff := by
    rw [BitVec.add_assoc]
    apply congrArg (sp + ·)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have heq1 : ptsToUninit (sp + 0x12e0#64) 0xe0 =
      (ptsToUninit (sp + 0x12e0#64) (preSz + 0x28) ∗
        ptsToUninit (sp + BitVec.ofNat 64 postOff) postSz) := by
    rw [← hsum, ptsToUninit_add (by omega), ha2]
  have heq2 : ptsToUninit (sp + 0x12e0#64) (preSz + 0x28) =
      (ptsToUninit (sp + 0x12e0#64) preSz ∗
        ptsToUninit (sp + BitVec.ofNat 64 decOff) 0x28) := by
    rw [ptsToUninit_add (by omega), ha1]
  rw [heq1, heq2]
  sep_perm

theorem merge_dec_end (sp : BitVec 64) :
    (ptsToUninit (sp + 0x1398#64) 0x28 ∗ ptsToUninit (sp + 0x12e0#64) 0xb8) ⊢
    ptsToUninit (sp + 0x12e0#64) 0xe0 := by
  have ha : (sp + 0x12e0#64) + BitVec.ofNat 64 0xb8 = sp + 0x1398#64 := by
    rw [BitVec.add_assoc]; rfl
  have heq : ptsToUninit (sp + 0x12e0#64) 0xe0 =
      (ptsToUninit (sp + 0x12e0#64) 0xb8 ∗ ptsToUninit (sp + 0x1398#64) 0x28) := by
    rw [show (0xe0 : Nat) = 0xb8 + 0x28 from rfl, ptsToUninit_add (by decide), ha]
  rw [heq]
  sep_perm

private theorem close_loop_step {onExit : ProcessOutcome → Prop}
    {sp keep19 keep20 elemPtr : BitVec 64}
    {P : SepProp} {heap : Nat → Nat → SepProp}
    {len calleeStack physAfter slotsAfter : Nat}
    {rbAnchor : MachineRegs} (targetPc : BitVec 64) (drop : SepProp) (rb1 : MachineRegs)
    (hinv : rb1.sp = sp ∧ rb1.x19 = keep19 ∧ rb1.x20 = keep20 ∧
      rb1.x21 = BitVec.ofNat 64 len ∧ rb1.x22 = elemPtr + 8#64 ∧ CsAboveX22 rbAnchor rb1)
    (hperm : P ⊢ drop ∗ regsOwn rb1 ∗ StackBelow sp calleeStack ∗
      ptsToUninit elemPtr 24 ∗ heap physAfter slotsAfter) :
    Reaches onExit targetPc P
      (fun pc' => ⌜pc' = targetPc⌝ ∗
        ∃ₛ r : MachineRegs,
          ⌜r.sp = sp ∧ r.x19 = keep19 ∧ r.x20 = keep20 ∧
            r.x21 = BitVec.ofNat 64 len ∧ r.x22 = elemPtr + 8#64 ∧ CsAboveX22 rbAnchor r⌝ ∗
          regsOwn r ∗ StackBelow sp calleeStack ∗
          ptsToUninit elemPtr 24 ∗ heap physAfter slotsAfter) := by
  refine Reaches.mono_pre (Entails.trans hperm (Entails.trans (sepConj_elim_right drop _) ?_))
    (Reaches.refl_post onExit targetPc _)
  refine pure_sepConj_intro_left rfl ?_
  exact Entails.trans (pure_sepConj_intro_left hinv Entails.rfl)
    (sepExists_intro (fun r =>
      ⌜r.sp = sp ∧ r.x19 = keep19 ∧ r.x20 = keep20 ∧
        r.x21 = BitVec.ofNat 64 len ∧ r.x22 = elemPtr + 8#64 ∧ CsAboveX22 rbAnchor r⌝ ∗
      regsOwn r ∗ StackBelow sp calleeStack ∗
      ptsToUninit elemPtr 24 ∗ heap physAfter slotsAfter) rb1)

private theorem close_loop_done {onExit : ProcessOutcome → Prop}
    {sp keep19 keep20 elemPtr : BitVec 64}
    {P : SepProp} {heap : Nat → Nat → SepProp}
    {sz calleeStack physAfter slotsAfter : Nat}
    {rbAnchor : MachineRegs} (targetPc : BitVec 64) (drop : SepProp) (rbEnd : MachineRegs)
    (hinv : rbEnd.sp = sp ∧ rbEnd.x19 = keep19 ∧ rbEnd.x20 = keep20 ∧ CsAboveX22 rbAnchor rbEnd)
    (hperm : P ⊢ drop ∗ regsOwn rbEnd ∗ StackBelow sp calleeStack ∗
      ptsToUninit elemPtr sz ∗ heap physAfter slotsAfter) :
    Reaches onExit targetPc P
      (fun pc' => ⌜pc' = targetPc⌝ ∗
        ∃ₛ r : MachineRegs,
          ⌜r.sp = sp ∧ r.x19 = keep19 ∧ r.x20 = keep20 ∧ CsAboveX22 rbAnchor r⌝ ∗
          regsOwn r ∗ StackBelow sp calleeStack ∗
          ptsToUninit elemPtr sz ∗ heap physAfter slotsAfter) := by
  refine Reaches.mono_pre (Entails.trans hperm (Entails.trans (sepConj_elim_right drop _) ?_))
    (Reaches.refl_post onExit targetPc _)
  refine pure_sepConj_intro_left rfl ?_
  exact Entails.trans (pure_sepConj_intro_left hinv Entails.rfl)
    (sepExists_intro (fun r =>
      ⌜r.sp = sp ∧ r.x19 = keep19 ∧ r.x20 = keep20 ∧ CsAboveX22 rbAnchor r⌝ ∗
      regsOwn r ∗ StackBelow sp calleeStack ∗
      ptsToUninit elemPtr sz ∗ heap physAfter slotsAfter) rbEnd)

/-! ## 2. Command Macros Generating Loop & Finisher Theorems for Each `OptPolyDecoderPBOwn` Site -/

private theorem len_sub1_eq {α : Type} {a b : α} {rest : List α} :
    BitVec.ofNat 64 (a :: b :: rest).length - 1#64 = BitVec.ofNat 64 (b :: rest).length := by
  simp only [List.length_cons]; bv_omega

private theorem len_tail_lt {α : Type} {a b : α} {rest : List α}
    (hlen : (a :: b :: rest).length < 2 ^ 63) : (b :: rest).length < 2 ^ 63 := by
  simp only [List.length_cons] at hlen ⊢; omega

private theorem elemPtr_step_eq (p x : BitVec 64) (hx : x = (p + 8#64) + 24#64) :
    x = (p + 24#64) + 8#64 := hx.trans (by bv_omega)

private theorem slice_bnd_step {α : Type} {a b : α} {rest : List α} {p : BitVec 64}
    (hbnd : p.toNat + (a :: b :: rest).length * 24 ≤ 2 ^ 64) :
    (p + 24#64).toNat + (b :: rest).length * 24 ≤ 2 ^ 64 := by
  simp only [List.length_cons] at hbnd ⊢; bv_omega

set_option hygiene false in
local macro "mk_poly_dec_loop" loopThm:ident ","
    backOff:num "," beqDoneOff:num "," bodyOff:num "," cbzCapOff:num "," callOff:num : command =>
  `(command|
    set_option maxHeartbeats 400000 in
    private theorem $loopThm {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
        (sp keep19 keep20 : BitVec 64)
        (calleeStack physAfter slotsAfter deallocSN : Nat)
        (rbAnchor : MachineRegs)
        (hpl : CliSpqrSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
        (hdealloc : DeallocOk pl ctx m deallocSN)
        (hsp_al : sp.toNat % 16 = 0) (hsp_bnd : calleeStack ≤ sp.toNat)
        (hstack : deallocSN ≤ calleeStack) :
        ∀ (v0 : List (BitVec 8)) (rest0 : List (List (BitVec 8)))
          (elemPtr : BitVec 64) (rb : MachineRegs),
          (v0 :: rest0).length < 2 ^ 63 →
          elemPtr.toNat + (v0 :: rest0).length * 24 ≤ 2 ^ 64 →
          rb.sp = sp → rb.x19 = keep19 → rb.x20 = keep20 →
          rb.x21 = BitVec.ofNat 64 (v0 :: rest0).length →
          rb.x22 = elemPtr + 8#64 →
          CsAboveX22 rbAnchor rb →
          ReachesAt onExit
            (pl.atomAddr spqrSendCoinsAtom.id + BitVec.ofNat 64 $bodyOff)
            (pl.atomAddr spqrSendCoinsAtom.id + 0x1d7c#64)
            (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
              SpqrByteVecOwn m.Block elemPtr .full v0 ∗
              SpqrByteVecSliceOwn m.Block (elemPtr + 24#64) .full rest0 ∗
              m.Heap physAfter slotsAfter)
            (∃ₛ rb' : MachineRegs,
              ⌜rb'.sp = sp ∧ rb'.x19 = keep19 ∧ rb'.x20 = keep20 ∧ CsAboveX22 rbAnchor rb'⌝ ∗
              regsOwn rb' ∗ StackBelow sp calleeStack ∗
              ptsToUninit elemPtr ((v0 :: rest0).length * 24) ∗
              m.Heap physAfter slotsAfter)
      | v0, rest0, elemPtr, rb, hlen, hbnd, hsp_rb, hx19, hx20, hx21, hx22, hcs0 => by
        unfold ReachesAt
        have _hvCall : pl.veneerAt spqrSendCoinsAtom.id $callOff = none :=
          hpl.no_veneers spqrSendCoinsAtom.id $callOff
        have hone : ReachesAt onExit
            (pl.atomAddr spqrSendCoinsAtom.id + BitVec.ofNat 64 $bodyOff)
            (pl.atomAddr spqrSendCoinsAtom.id + BitVec.ofNat 64 $backOff)
            (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
              SpqrByteVecOwn m.Block elemPtr .full v0 ∗ m.Heap physAfter slotsAfter)
            (∃ₛ rb1 : MachineRegs,
              ⌜rb1.sp = sp ∧ rb1.x19 = keep19 ∧ rb1.x20 = keep20 ∧
                rb1.x21 = BitVec.ofNat 64 (v0 :: rest0).length ∧
                rb1.x22 = elemPtr + 8#64 ∧ CsAboveX22 rbAnchor rb1⌝ ∗
              regsOwn rb1 ∗ StackBelow sp calleeStack ∗
              ptsToUninit elemPtr 24 ∗ m.Heap physAfter slotsAfter) := by
          unfold ReachesAt
          rw [regs_with_sp_x19_to_x22 hsp_rb hx19 hx20 hx21 hx22]
          refine reaches_open_byteVec elemPtr v0 (by sep_frame; exact Entails.rfl)
            fun cap_v buf_v hlen_v hcap_v hbnz_v hbnd_v => ?_
          sym_steps to $cbzCapOff
          sym_branch hcbz
          · have hc0 : cap_v = 0 := (cap_ofNat64_eq_zero_iff hcap_v).mp hcbz
            subst hc0; simp only [ite_true]
            sym_bind_regs rb1
            refine reaches_forget_vecHdr24 elemPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
            have hcs1 : CsAboveX22 rbAnchor rb1 := cs22_step hcs0 (by exact {})
            exact close_loop_step (pl.atomAddr spqrSendCoinsAtom.id + BitVec.ofNat 64 $backOff)
              ctx rb1 ⟨rfl, rfl, rfl, rfl, rfl, hcs1⟩ (by sep_frame)
          · have hc_ne : cap_v ≠ 0 := fun h0 => by subst h0; simp at hcbz
            simp only [hc_ne, ite_false]
            refine reaches_forget_ptsTo buf_v v0.length (by sep_frame; exact Entails.rfl) rfl ?_
            refine reaches_merge_uninit_at buf_v (buf_v + BitVec.ofNat 64 v0.length)
              v0.length (cap_v - v0.length) cap_v
              rfl (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
            sym_steps to $callOff
            sym_call (dealloc_no_refund_ok m buf_v cap_v physAfter slotsAfter deallocSN hdealloc)
            rw [callee_saved_regs_eq hcs]
            have hcs1 : CsAboveX22 rbAnchor rb_ret := cs22_call (cs22_step hcs0 (by exact {})) hcs
            have hsp1 : rb_ret.sp = sp := by rw [← callee_saved_regs_eq hcs]
            have hx19_1 : rb_ret.x19 = keep19 := by rw [← callee_saved_regs_eq hcs]
            have hx20_1 : rb_ret.x20 = keep20 := by rw [← callee_saved_regs_eq hcs]
            have hx21_1 : rb_ret.x21 = BitVec.ofNat 64 (v0 :: rest0).length := by
              rw [← callee_saved_regs_eq hcs]
            have hx22_1 : rb_ret.x22 = elemPtr + 8#64 := by rw [← callee_saved_regs_eq hcs]
            rw [regs_with_sp_x19_to_x22 hsp1 hx19_1 hx20_1 hx21_1 hx22_1]
            sym_steps to $backOff
            sym_bind_regs rb2
            refine reaches_forget_vecHdr24 elemPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
            have hcs2 : CsAboveX22 rbAnchor rb2 := cs22_step hcs1 (by exact {})
            exact close_loop_step (pl.atomAddr spqrSendCoinsAtom.id + BitVec.ofNat 64 $backOff)
              ctx rb2 ⟨rfl, rfl, rfl, rfl, rfl, hcs2⟩ (by sep_perm)
        refine reaches_bind_framed
          (Frame := ctx ∗ SpqrByteVecSliceOwn m.Block (elemPtr + 24#64) .full rest0)
          (by rw [pers_dup ctx]; sep_perm) hone ?_
        rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun rb1 => ?_
        rw [Carbon.sepConj_assoc]; refine Reaches.pure_left
          fun ⟨hsp1, hx19_1, hx20_1, hx21_1, hx22_1, hcs1⟩ => ?_
        rw [regs_with_sp_x19_to_x22 hsp1 hx19_1 hx20_1 hx21_1 hx22_1]
        cases rest0 with
        | nil =>
          dsimp only [SpqrByteVecSliceOwn, RustVecU8SliceOwn, List.length_singleton]
          sym_steps to 0x1d7c
          sym_bind_regs rbEnd
          have hcsE : CsAboveX22 rbAnchor rbEnd := cs22_step hcs1 (by exact {})
          exact close_loop_done (pl.atomAddr spqrSendCoinsAtom.id + 0x1d7c#64)
            ctx rbEnd ⟨rfl, rfl, rfl, hcsE⟩ (by sep_frame)
        | cons v1 rest1 =>
          dsimp only [SpqrByteVecSliceOwn, RustVecU8SliceOwn]
          sym_steps to $beqDoneOff
          sym_branch hbeq
          · exfalso
            have heq1 : BitVec.ofNat 64 (rest1.length + 1 + 1) = 1#64 := eq_of_beq hbeq
            have htn := congrArg BitVec.toNat heq1
            simp only [List.length_cons] at hlen
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
            change rest1.length + 1 + 1 = 1 at htn; omega
          · sym_bind_regs rbNext
            have hrec := $loopThm m sp keep19 keep20 calleeStack physAfter slotsAfter deallocSN
              rbAnchor hpl hcode hdealloc hsp_al hsp_bnd hstack v1 rest1 (elemPtr + 24#64) rbNext
              (len_tail_lt hlen) (slice_bnd_step hbnd)
              rfl rfl rfl (len_sub1_eq (a := v0)) (by dsimp only [rbNext]; clear rbNext; bv_omega)
              (cs22_step hcs1 (by exact {}))
            refine reaches_bind_framed (Frame := ctx ∗ ptsToUninit elemPtr 24)
              (by rw [pers_dup ctx]; sep_perm) hrec ?_
            rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun rbEnd => ?_
            rw [Carbon.sepConj_assoc]; refine Reaches.pure_left
              fun ⟨hspE, hx19E, hx20E, hcsE⟩ => ?_
            refine reaches_merge_uninit elemPtr 24 ((v1 :: rest1).length * 24)
              (by simp only [List.length_cons] at hbnd ⊢; omega)
              (by sep_frame; exact Entails.rfl) ?_
            rw [show 24 + (v1 :: rest1).length * 24 = (v0 :: v1 :: rest1).length * 24 by
              simp only [List.length_cons]; omega]
            exact close_loop_done (pl.atomAddr spqrSendCoinsAtom.id + 0x1d7c#64)
              ctx rbEnd ⟨hspE, hx19E, hx20E, hcsE⟩ (by sep_perm))

set_option hygiene false in
local macro "mk_poly_dec_finish" finishThm:ident "," loopThm:ident ","
    decOff:num "," decOff8:num "," decOff16:num ","
    entryOff:num "," beqNoneOff:num "," cbzLenOff:num "," bodyOff:num : command =>
  `(command|
    set_option maxHeartbeats 400000 in
    theorem $finishThm {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx RestStack : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
        (sp x23 : BitVec 64) (calleeStack physAfter slotsAfter deallocSN : Nat)
        (rb0 rb : MachineRegs) (optDec : Option PolynomialDecoder)
        (hpl : CliSpqrSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
        (hdealloc : DeallocOk pl ctx m deallocSN)
        (hsp_al : sp.toNat % 16 = 0) (hsp_bnd : calleeStack ≤ sp.toNat)
        (hstack : deallocSN ≤ calleeStack)
        (hinv : DropRegsInv rb0 sp x23 rb)
        (hreclaim :
          (ptsToUninit (sp + BitVec.ofNat 64 $decOff) 0x28 ∗ RestStack) ⊢
          ptsToUninit (sp + 0x12e0#64) 0xe0) :
        Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + BitVec.ofNat 64 $entryOff)
          (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
            OptPolyDecoderPBOwn m.Block (sp + BitVec.ofNat 64 $decOff) .full optDec ∗
            RestStack ∗ m.Heap physAfter slotsAfter)
          (InnerDropPost11fc pl m.Heap sp x23 calleeStack physAfter slotsAfter rb0) := by
      rw [regs_with_sp hinv.1]
      let pDec := sp + BitVec.ofNat 64 $decOff
      cases optDec with
      | none =>
        dsimp only [OptPolyDecoderPBOwn]
        refine reaches_open_niche (sp + BitVec.ofNat 64 $decOff) vecNoneNicheWord 32
          (by sep_frame; exact Entails.rfl) fun tail htail => ?_
        sym_steps to 0x11fc
        sym_bind_regs rb1
        refine reaches_forget_niche_tail (sp + BitVec.ofNat 64 $decOff) vecNoneNicheWord 0x28
          (by sep_frame; exact Entails.rfl) (by omega) (by decide) ?_
        refine Reaches.mono_pre
          (Entails.trans (by sep_frame; exact Entails.rfl :
            _ ⊢ (ptsToUninit (sp + BitVec.ofNat 64 $decOff) 0x28 ∗ RestStack) ∗ _)
            (sepConj_mono_left _ hreclaim)) ?_
        exact close_at_11fc ctx rb1 (dropRegsInv_of_step hinv) (by sep_perm)
      | some pb =>
        dsimp only [OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, ProtoPolyDecoderOwn]
        sym_open_inv as ⟨pad, _hbnd40, hpad⟩
        refine reaches_forget_ptsTo (pDec + 0x18#64) 4
          (by sep_frame; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (pDec + 0x1c#64) 4
          (by sep_frame; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (pDec + 0x20#64) 1
          (by sep_frame; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (pDec + 0x21#64) 7
          (by sep_frame; exact Entails.rfl) hpad ?_
        refine reaches_merge_uninit_at (pDec + 0x18#64) (pDec + 0x1c#64) 4 4 8
          (by rw [BitVec.add_assoc]; rfl) rfl (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_at (pDec + 0x20#64) (pDec + 0x21#64) 1 7 8
          (by rw [BitVec.add_assoc]; rfl) rfl (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_at (pDec + 0x18#64) (pDec + 0x20#64) 8 8 16
          (by rw [BitVec.add_assoc]; rfl) rfl (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_open_nestedVec pDec (pbToProtoPolyDecoder pb).pts
          (by sep_frame; exact Entails.rfl) fun cap bufPtr hlen hcap24 hbnz _ hbndBuf => ?_
        have hcap : cap < 2 ^ 63 := by omega
        dsimp only [pDec]
        sym_steps to $beqNoneOff
        sym_branch hbeq
        · exfalso
          have hne := ofNat64_add_k_ne_zero hcap (k := 1) (by decide) (by decide)
          simp_all
        · have ha8 : sp + BitVec.ofNat 64 $decOff8 = (sp + BitVec.ofNat 64 $decOff) + 8#64 := by
            rw [BitVec.add_assoc]; rfl
          have ha16 : sp + BitVec.ofNat 64 $decOff16 = (sp + BitVec.ofNat 64 $decOff) + 16#64 := by
            rw [BitVec.add_assoc]; rfl
          rw [← ha8, ← ha16]
          sym_steps to $cbzLenOff
          rw [ha8, ha16]
          refine reaches_forget_vecHdr24 (sp + BitVec.ofNat 64 $decOff) _ _ _
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (sp + BitVec.ofNat 64 $decOff) 24 16 (by decide)
            (by sep_frame; exact Entails.rfl) ?_
          rw [show (24 + 16 : Nat) = 0x28 from rfl]
          refine Reaches.mono_pre
            (Entails.trans (by sep_frame; exact Entails.rfl :
              _ ⊢ (ptsToUninit (sp + BitVec.ofNat 64 $decOff) 0x28 ∗ RestStack) ∗ _)
              (sepConj_mono_left _ hreclaim)) ?_
          cases hpts : (pbToProtoPolyDecoder pb).pts with
          | nil =>
            simp only [List.length_nil, Nat.zero_mul, Nat.sub_zero]
            sym_steps to 0x1d7c
            sym_bind_regs rbD
            refine Reaches.mono_pre ?_
              (reach_1d7c_dealloc m sp x23 bufPtr cap calleeStack physAfter slotsAfter deallocSN
                rb0 rbD hpl hcode hdealloc hsp_al hsp_bnd hstack hcap hbnz
                (dropRegsInv_of_step hinv) rfl rfl)
            by_cases hc0 : cap = 0
            · subst hc0; simp only [ite_true]; sep_perm
            · simp only [hc0, ite_false, SpqrByteVecSliceOwn, RustVecU8SliceOwn]
              have hb0 : bufPtr + 0#64 = bufPtr := by bv_omega
              rw [hb0]; sep_frame
          | cons v0 rest0 =>
            have hc_ne : cap ≠ 0 := by
              rw [hpts] at hlen; simp only [List.length_cons] at hlen; omega
            simp only [hc_ne, ite_false]
            sym_branch hcbzL
            · exfalso
              have h0 : (v0 :: rest0).length = 0 :=
                (cap_ofNat64_eq_zero_iff (by rw [hpts] at hlen; omega)).mp hcbzL
              simp at h0
            · sym_steps to $bodyOff
              sym_bind_regs rbLoop
              dsimp only [SpqrByteVecSliceOwn, RustVecU8SliceOwn]
              have hlen_lt : (v0 :: rest0).length < 2 ^ 63 := by rw [hpts] at hlen; omega
              have hbnd_slice : bufPtr.toNat + (v0 :: rest0).length * 24 ≤ 2 ^ 64 := by
                rw [hpts] at hlen
                have : (v0 :: rest0).length * 24 ≤ cap * 24 := Nat.mul_le_mul_right 24 hlen
                omega
              have hloop := $loopThm m sp bufPtr (BitVec.ofNat 64 cap)
                calleeStack physAfter slotsAfter deallocSN rbLoop
                hpl hcode hdealloc hsp_al hsp_bnd hstack
                v0 rest0 bufPtr rbLoop hlen_lt hbnd_slice
                rfl rfl rfl rfl rfl (by exact {})
              refine reaches_bind_framed
                (Frame := ctx ∗ ptsToUninit (sp + 0x12e0#64) 0xe0 ∗
                  ptsToUninit (bufPtr + BitVec.ofNat 64 ((v0 :: rest0).length * 24))
                    ((cap - (v0 :: rest0).length) * 24) ∗
                  m.Block bufPtr (cap * 24))
                (by rw [pers_dup ctx]; sep_perm) hloop ?_
              rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun rbEnd => ?_
              rw [Carbon.sepConj_assoc]; refine Reaches.pure_left
                fun ⟨hspE, hx19E, hx20E, hcsE⟩ => ?_
              have htot_mul :
                  (v0 :: rest0).length * 24 + (cap - (v0 :: rest0).length) * 24 = cap * 24 := by
                rw [hpts] at hlen
                have hsub_add : (v0 :: rest0).length + (cap - (v0 :: rest0).length) = cap := by
                  omega
                calc (v0 :: rest0).length * 24 + (cap - (v0 :: rest0).length) * 24
                  _ = ((v0 :: rest0).length + (cap - (v0 :: rest0).length)) * 24 :=
                    (Nat.add_mul _ _ 24).symm
                  _ = cap * 24 := by rw [hsub_add]
              refine reaches_merge_uninit_at bufPtr
                (bufPtr + BitVec.ofNat 64 ((v0 :: rest0).length * 24))
                ((v0 :: rest0).length * 24) ((cap - (v0 :: rest0).length) * 24) (cap * 24)
                rfl htot_mul (by omega) (by sep_frame; exact Entails.rfl) ?_
              have hinvE : DropRegsInv rb0 sp x23 rbEnd :=
                dropRegsInv_of_cs22 hcsE hspE hinv.2.1 hinv.2.2
              refine Reaches.mono_pre ?_
                (reach_1d7c_dealloc m sp x23 bufPtr cap calleeStack physAfter slotsAfter deallocSN
                  rb0 rbEnd hpl hcode hdealloc hsp_al hsp_bnd hstack hcap hbnz
                  hinvE hx19E hx20E)
              simp only [hc_ne, ite_false]; sep_perm)

/-! ## 3. Concrete Instantiations A (`0x1aa0`, `0x1b98`, `0x1d38`) -/

mk_poly_dec_loop loop_1aa0, 0x1ac0, 0x1ac8, 0x1acc, 0x1ad0, 0x1adc
mk_poly_dec_finish finish_opt_poly_dec_1aa0, loop_1aa0, 0x1350, 0x1358, 0x1360, 0x1aa0, 0x1aa8, 0x1ab4, 0x1acc

mk_poly_dec_loop loop_1b98, 0x1bb8, 0x1bc0, 0x1bc4, 0x1bc8, 0x1bd4
mk_poly_dec_finish finish_opt_poly_dec_1b98, loop_1b98, 0x1370, 0x1378, 0x1380, 0x1b98, 0x1ba0, 0x1bac, 0x1bc4

mk_poly_dec_loop loop_1d38, 0x1d58, 0x1d60, 0x1d64, 0x1d68, 0x1d74
mk_poly_dec_finish finish_opt_poly_dec_1d38, loop_1d38, 0x1338, 0x1340, 0x1348, 0x1d38, 0x1d40, 0x1d4c, 0x1d64

end LibsignalBinary.Proofs.Cli.SpqrSendStateDropDec
