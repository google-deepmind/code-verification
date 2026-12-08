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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDropBase

/-!
# SPQR v1.6.0 Array, `PolyEncoder`, & Runtime `Unchunked` Drop Glues (`ProtoDropStates`)

Proves `0-sorry` `AbiCallOk` contracts (`StatesDefs.dropGlueSpec`) and shared runtime helpers in
`LibsignalBinary`:
1. `[Poly; 16]` (`PolySliceOwn` & `PointSliceOwn`), `[SortedSet<Pt>; 16]` (`SortedSetSliceOwn`),
   and `PolyEncoder` (`PolyEncoderOwn` & `PolyEncoderTag64Own`),
2. `unchunked::send_ek::EkSent` (`0x50` B) and `unchunked::send_ct::{Ct1Sent, Ct1SentEkReceived}` (`0x80` B),
3. Shared `bvec*_to_slice` and `step_base_*` combinators for `ProtoDrop`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDropStates

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_elim sepExists_sepConj_left
  bupd_mono bupd_frame_l bupd_frame_r bupd_sepConj
  ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.LibsignalSession (ShaCompress)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (
  Poly Point SortedSetPt PolyEncoder PolyDecoder spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSent)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent Ct1SentEkReceived)
open LibsignalBinary.Proofs.Spqr.Defs (
  gf16ListLeBytes ptListLeBytes SpqrByteVecOwn SpqrByteVecSliceOwn AuthenticatorOwn
  PolySliceOwn PointSliceOwn PolyEncoderOwn SortedSetSliceOwn PolyDecoderOwn reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  PolyEncoderTag64Own polyEncoderTag64Own_entails_polyEncoderOwn
  UnchunkedEkSentOwn UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoDropBase (
  dropGlueSortedSet16Atom dropGluePoly16Atom dropGluePolyEncoderAtom
  dropGlueUnchunkedCt1SentAtom dropGlueUnchunkedEkSentAtom
  ProtoDropPlacement ProtoDropCodeCtx
  dealloc_no_refund_ok dropGlueFixedSpec dropGlue_of_fixed
  FlatVecSliceOwn polySliceOwn_eq_flatVecSliceOwn pointSliceOwn_eq_flatVecSliceOwn
  sortedSetSliceOwn_eq_flatVecSliceOwn
  DropSliceReady flatVecSliceOwn_to_dropSliceReady byteVecSliceOwn_to_dropSliceReady
  merge_slot_uninit pair_u32_pad4_to_uninit8 decoder_tail16_to_uninit
  unpack_dropSlotReady5 cap_ofNat64_eq_zero_iff callee_saved_regs_eq
  lsl1_cap_toNat lsl2_cap_toNat
)

/-! ## 1. Linear Slot-Join Combinators & 16-Way Array Drop Glues -/

theorem fold_stackSlots4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C R0 S1 S2 S3 S4 U D H : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (C ∗ R0 ∗ (S3 ∗ S1 ∗ S2 ∗ S4) ∗ U ∗ D ∗ H) post) :
    Reaches onExit pc (C ∗ R0 ∗ S1 ∗ S2 ∗ S3 ∗ S4 ∗ U ∗ D ∗ H) post :=
  Reaches.mono_pre (by sep_perm) h

theorem join_slot_bupd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb_frame rb_cur : MachineRegs} {P_rest Q_rest : SepProp}
    {post : BitVec 64 → SepProp} (hcs : CalleeSavedPreserved rb_frame rb_cur)
    (hnext : ∀ rb_next : MachineRegs, CalleeSavedPreserved rb_frame rb_next →
      Reaches onExit pc (ctx ∗ regsOwn rb_next ∗ Q_rest) post)
    (hbupd : P_rest ⊢ |==> Q_rest) :
    Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ P_rest) post := by
  refine Reaches.bupd_left (Q := ctx ∗ regsOwn rb_cur ∗ Q_rest) ?_ (hnext rb_cur hcs)
  exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hbupd))
    (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _))

theorem bupd_rest {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb_cur : MachineRegs} {P_rest : SepProp} (Q_rest : SepProp)
    {post : BitVec 64 → SepProp} (hbupd : P_rest ⊢ |==> Q_rest)
    (hreach : Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ Q_rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ P_rest) post := by
  refine Reaches.bupd_left (Q := ctx ∗ regsOwn rb_cur ∗ Q_rest) ?_ hreach
  exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hbupd))
    (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _))

theorem add_ofNat_bound {p : BitVec 64} {a b : Nat} (hb : 0 < b) (h : p.toNat + (a + b) ≤ 2 ^ 64) :
    (p + BitVec.ofNat 64 a).toNat + b ≤ 2 ^ 64 := by
  have ha : a < 2 ^ 64 := by omega
  have hp : p.toNat + a < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hp]; omega

set_option hygiene false in
macro "prove_cs" : tactic =>
  `(tactic| (
    repeat (cases ‹CalleeSavedPreserved _ _›)
    constructor <;> first | rfl | (try dsimp only [rb_frame] at *; simp only [*])))

set_option hygiene false in
local macro "join_drop_slot16" atomIdent:ident "," offLit:num "," nextOffLit:num "," remLit:num ","
    nextPcLit:num "," venOff:num "," elemSz:num "," lslLem:ident "," hvenFn:ident : tactic =>
  `(tactic| (
    suffices hnext : ∀ rb_next : MachineRegs, CalleeSavedPreserved rb_frame rb_next →
        Reaches onExit (pl.atomAddr ($atomIdent).id + BitVec.ofNat 64 $nextPcLit)
          (ctx ∗ regsOwn rb_next ∗ stackSlots ∗ ptsToUninit basePtr $nextOffLit ∗
            DropSliceReady m.Block $elemSz (basePtr + BitVec.ofNat 64 $nextOffLit) $remLit ∗
            m.Heap physAvail slotsAvail) postGoal by
      intro rb_cur hcs_cur; rw [← callee_saved_regs_eq hcs_cur]
      refine unpack_dropSlotReady5 fun cap bufPtr lenWord _h24 hcap63 hreq63 hne => ?_
      have hnext_addr : (basePtr + BitVec.ofNat 64 $offLit) + 24#64 =
          basePtr + BitVec.ofNat 64 $nextOffLit := by rw [BitVec.add_assoc]; rfl
      rw [hnext_addr]; sym_steps; sym_branch hcbz
      · have hcap0 : cap = 0 := (cap_ofNat64_eq_zero_iff hcap63).mp hcbz
        subst hcap0; simp only [↓reduceIte, emp_sepConj]
        refine join_slot_bupd (by prove_cs) hnext ?_
        sep_rw [merge_slot_uninit basePtr (basePtr + BitVec.ofNat 64 $offLit) 0#64
          bufPtr lenWord $offLit $nextOffLit rfl (by decide) (by omega)]
        sep_frame
      · have hcap0 : cap ≠ 0 := by rintro rfl; simp at hcbz
        simp only [hcap0, ↓reduceIte]
        have _hven : pl.veneerAt ($atomIdent).id $venOff = none := $hvenFn $venOff (by decide)
        dsimp only [stackSlots]; sym_steps
        have _hlsl : _ = cap * $elemSz := $lslLem hreq63
        sym_call (dealloc_no_refund_ok m bufPtr (cap * $elemSz) physAvail slotsAvail deallocSN hdealloc_ok)
        refine join_slot_bupd (by prove_cs) hnext ?_
        dsimp only [stackSlots]
        sep_rw [merge_slot_uninit basePtr (basePtr + BitVec.ofNat 64 $offLit) (BitVec.ofNat 64 cap)
          bufPtr lenWord $offLit $nextOffLit rfl (by decide) (by omega)]
        sep_frame))

set_option hygiene false in
local macro "prove_flat16_tail8" atomIdent:ident "," elemSz:num "," lslLem:ident ","
    venProj:ident : tactic =>
  `(tactic| (
    have hven_fn := hpl.$venProj
    let rb_frame : MachineRegs := { rb with x19 := basePtr, x29 := rb.sp - 32#64, sp := rb.sp - 32#64 }
    let stackSlots : SepProp :=
      ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x19) ∗
      ptsToUninit (rb.sp - 32#64 + 16#64 + 8#64) 8 ∗ StackBelow (rb.sp - 32#64) deallocSN
    set postGoal : BitVec 64 → SepProp := fun pc' =>
      ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (32 + deallocSN) ∗
        (ptsToUninit basePtr 0x180 ∗ m.Heap physAvail slotsAvail)
    change ∀ rb_next : MachineRegs, CalleeSavedPreserved rb_frame rb_next →
      Reaches onExit _ (ctx ∗ regsOwn rb_next ∗ stackSlots ∗ ptsToUninit basePtr 192 ∗
        DropSliceReady m.Block $elemSz (basePtr + BitVec.ofNat 64 192) 8 ∗
        m.Heap physAvail slotsAvail) postGoal
    join_drop_slot16 $atomIdent, 192, 216, 7, 0xe8, 0xe4, $elemSz, $lslLem, hven_fn
    join_drop_slot16 $atomIdent, 216, 240, 6, 0x100, 0xfc, $elemSz, $lslLem, hven_fn
    join_drop_slot16 $atomIdent, 240, 264, 5, 0x118, 0x114, $elemSz, $lslLem, hven_fn
    join_drop_slot16 $atomIdent, 264, 288, 4, 0x130, 0x12c, $elemSz, $lslLem, hven_fn
    join_drop_slot16 $atomIdent, 288, 312, 3, 0x148, 0x144, $elemSz, $lslLem, hven_fn
    join_drop_slot16 $atomIdent, 312, 336, 2, 0x160, 0x15c, $elemSz, $lslLem, hven_fn
    join_drop_slot16 $atomIdent, 336, 360, 1, 0x178, 0x174, $elemSz, $lslLem, hven_fn
    intro rb15 hcs15; rw [← callee_saved_regs_eq hcs15]
    refine unpack_dropSlotReady5 fun cap15 bufPtr15 lenWord15 _h24 hcap15 hreq15 hne15 => ?_
    have hd0 : DropSliceReady m.Block $elemSz (basePtr + 360#64 + 24#64) 0 = emp := rfl
    rw [hd0, emp_sepConj]; dsimp only [stackSlots]; sym_steps; sym_branch hcbz15
    · have hc15 : cap15 = 0 := (cap_ofNat64_eq_zero_iff hcap15).mp hcbz15
      subst hc15; simp only [↓reduceIte, emp_sepConj]; sym_steps
      refine bupd_rest (stackSlots ∗ ptsToUninit basePtr 384 ∗ m.Heap physAvail slotsAvail)
        (by dsimp only [stackSlots]
            sep_rw [merge_slot_uninit basePtr (basePtr + 360#64) 0#64 bufPtr15 lenWord15
              360 384 rfl rfl (by omega)]
            sep_frame) ?_
      dsimp only [stackSlots, postGoal]; sym_stack_free; sym_ret
    · have hc15 : cap15 ≠ 0 := by rintro rfl; simp at hcbz15
      simp only [hc15, ↓reduceIte]
      have _hven15 : pl.veneerAt ($atomIdent).id 0x194 = none := hven_fn 0x194 (by decide)
      sym_steps to 0x194
      have _hlsl15 : _ = cap15 * $elemSz := $lslLem hreq15
      refine bupd_rest
        (stackSlots ∗ ptsToUninit bufPtr15 (cap15 * $elemSz) ∗ m.Block bufPtr15 (cap15 * $elemSz) ∗
          ptsToUninit basePtr 384 ∗ m.Heap physAvail slotsAvail)
        (by dsimp only [stackSlots]
            sep_rw [merge_slot_uninit basePtr (basePtr + 360#64) (BitVec.ofNat 64 cap15) bufPtr15
              lenWord15 360 384 rfl rfl (by omega)]
            sep_frame) ?_
      dsimp only [stackSlots, postGoal]; sym_stack_free
      sym_call (dealloc_no_refund_ok m bufPtr15 (cap15 * $elemSz) physAvail slotsAvail deallocSN hdealloc_ok) <;>
        sep_frame))

set_option hygiene false in
local macro "prove_flat16_head8" atomIdent:ident "," elemSz:num "," lslLem:ident ","
    venProj:ident "," tailThm:ident : tactic =>
  `(tactic| (
    have hcode : ctx ⊢ CodeAtomLoaded $atomIdent pl :=
      Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
    have hven_fn := hpl.$venProj
    apply AbiCallOk.of_exact_stack; intro rb hsp
    dsimp only [dropGlueFixedSpec, dropGlueSpec]
    refine reaches_pull_pure_4 fun ⟨hx0, hbnd384⟩ => ?_
    subst hx0; set basePtr := rb.x0
    set postGoal : BitVec 64 → SepProp := fun pc' =>
      ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (32 + deallocSN) ∗
        (ptsToUninit basePtr 0x180 ∗ m.Heap physAvail slotsAvail)
    refine Reaches.bupd_left
      (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + deallocSN) ∗
        ptsToUninit basePtr 0 ∗ DropSliceReady m.Block $elemSz basePtr 16 ∗
        m.Heap physAvail slotsAvail)
      (by rw [ptsToUninit_zero basePtr, ← hlen16]
          sep_rw [flatVecSliceOwn_to_dropSliceReady m basePtr bss]; sep_frame) ?_
    sym_stack_alloc 32; sym_steps to 0x0c; rw [Nat.add_sub_cancel_left]
    let rb_frame : MachineRegs := { rb with x19 := basePtr, x29 := rb.sp - 32#64, sp := rb.sp - 32#64 }
    let stackSlots : SepProp :=
      ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x19) ∗
      ptsToUninit (rb.sp - 32#64 + 16#64 + 8#64) 8 ∗ StackBelow (rb.sp - 32#64) deallocSN
    refine fold_stackSlots4 ?_
    change Reaches onExit _ (ctx ∗ regsOwn _ ∗ stackSlots ∗ ptsToUninit basePtr 0 ∗
      DropSliceReady m.Block $elemSz basePtr 16 ∗ m.Heap physAvail slotsAvail) postGoal
    suffices hslot1 : ∀ rb_next : MachineRegs, CalleeSavedPreserved rb_frame rb_next →
        Reaches onExit (pl.atomAddr ($atomIdent).id + BitVec.ofNat 64 0x28)
          (ctx ∗ regsOwn rb_next ∗ stackSlots ∗ ptsToUninit basePtr 24 ∗
            DropSliceReady m.Block $elemSz (basePtr + BitVec.ofNat 64 24) 15 ∗
            m.Heap physAvail slotsAvail) postGoal by
      refine unpack_dropSlotReady5 fun cap bufPtr lenWord _h24 hcap63 hreq63 hne => ?_
      sym_steps; sym_branch hcbz
      · have hcap0 : cap = 0 := (cap_ofNat64_eq_zero_iff hcap63).mp hcbz
        subst hcap0; simp only [↓reduceIte, emp_sepConj]
        refine join_slot_bupd (by prove_cs) hslot1 ?_
        sep_rw [merge_slot_uninit basePtr basePtr 0#64 bufPtr lenWord 0 24 (by simp) rfl (by omega)]
        sep_frame
      · have hcap0 : cap ≠ 0 := by rintro rfl; simp at hcbz
        simp only [hcap0, ↓reduceIte]
        have _hven : pl.veneerAt ($atomIdent).id 0x24 = none := hven_fn 0x24 (by decide)
        dsimp only [stackSlots]; sym_steps
        have _hlsl : _ = cap * $elemSz := $lslLem hreq63
        sym_call (dealloc_no_refund_ok m bufPtr (cap * $elemSz) physAvail slotsAvail deallocSN hdealloc_ok)
        refine join_slot_bupd (by prove_cs) hslot1 ?_
        dsimp only [stackSlots]
        sep_rw [merge_slot_uninit basePtr basePtr (BitVec.ofNat 64 cap) bufPtr lenWord
          0 24 (by simp) rfl (by omega)]
        sep_frame
    join_drop_slot16 $atomIdent, 24, 48, 14, 0x40, 0x3c, $elemSz, $lslLem, hven_fn
    join_drop_slot16 $atomIdent, 48, 72, 13, 0x58, 0x54, $elemSz, $lslLem, hven_fn
    join_drop_slot16 $atomIdent, 72, 96, 12, 0x70, 0x6c, $elemSz, $lslLem, hven_fn
    join_drop_slot16 $atomIdent, 96, 120, 11, 0x88, 0x84, $elemSz, $lslLem, hven_fn
    join_drop_slot16 $atomIdent, 120, 144, 10, 0xa0, 0x9c, $elemSz, $lslLem, hven_fn
    join_drop_slot16 $atomIdent, 144, 168, 9, 0xb8, 0xb4, $elemSz, $lslLem, hven_fn
    join_drop_slot16 $atomIdent, 168, 192, 8, 0xd0, 0xcc, $elemSz, $lslLem, hven_fn
    exact $tailThm m rb basePtr physAvail slotsAvail deallocSN hbnd384 hsp hsp_bound hpl hcode hdealloc_ok))

set_option maxHeartbeats 300000 in
private theorem drop_poly16_tail8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (rb : MachineRegs)
    (basePtr : BitVec 64) (physAvail slotsAvail deallocSN : Nat)
    (hbnd384 : basePtr.toNat + 384 ≤ 2 ^ 64) (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bound : 32 ≤ rb.sp.toNat) (hpl : ProtoDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropGluePoly16Atom pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req phys slots deallocSN)) :
    ∀ rb_next : MachineRegs,
      CalleeSavedPreserved { rb with x19 := basePtr, x29 := rb.sp - 32#64, sp := rb.sp - 32#64 } rb_next →
      Reaches onExit (pl.atomAddr dropGluePoly16Atom.id + BitVec.ofNat 64 0xd0)
        (ctx ∗ regsOwn rb_next ∗
          (ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
            ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x19) ∗
            ptsToUninit (rb.sp - 32#64 + 16#64 + 8#64) 8 ∗ StackBelow (rb.sp - 32#64) deallocSN) ∗
          ptsToUninit basePtr 192 ∗
          DropSliceReady m.Block 2 (basePtr + BitVec.ofNat 64 192) 8 ∗
          m.Heap physAvail slotsAvail)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp (32 + deallocSN) ∗
          (ptsToUninit basePtr 384 ∗ m.Heap physAvail slotsAvail)) := by
  prove_flat16_tail8 dropGluePoly16Atom, 2, lsl1_cap_toNat, ven_poly16

set_option maxHeartbeats 300000 in
theorem drop_glue_poly16_flat_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (basePtr : BitVec 64)
    (bss : List (List (BitVec 8))) (physAvail slotsAvail deallocSN : Nat) (hlen16 : bss.length = 16)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGluePoly16Atom.id) ctx
      (dropGlueFixedSpec m.Heap basePtr 0x180
        (FlatVecSliceOwn m.Block 2 2 basePtr bss) physAvail slotsAvail (32 + deallocSN)) := by
  prove_flat16_head8 dropGluePoly16Atom, 2, lsl1_cap_toNat, ven_poly16, drop_poly16_tail8

set_option maxHeartbeats 300000 in
private theorem drop_sorted_set16_tail8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (rb : MachineRegs)
    (basePtr : BitVec 64) (physAvail slotsAvail deallocSN : Nat)
    (hbnd384 : basePtr.toNat + 384 ≤ 2 ^ 64) (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bound : 32 ≤ rb.sp.toNat) (hpl : ProtoDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropGlueSortedSet16Atom pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req phys slots deallocSN)) :
    ∀ rb_next : MachineRegs,
      CalleeSavedPreserved { rb with x19 := basePtr, x29 := rb.sp - 32#64, sp := rb.sp - 32#64 } rb_next →
      Reaches onExit (pl.atomAddr dropGlueSortedSet16Atom.id + BitVec.ofNat 64 0xd0)
        (ctx ∗ regsOwn rb_next ∗
          (ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
            ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x19) ∗
            ptsToUninit (rb.sp - 32#64 + 16#64 + 8#64) 8 ∗ StackBelow (rb.sp - 32#64) deallocSN) ∗
          ptsToUninit basePtr 192 ∗
          DropSliceReady m.Block 4 (basePtr + BitVec.ofNat 64 192) 8 ∗
          m.Heap physAvail slotsAvail)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp (32 + deallocSN) ∗
          (ptsToUninit basePtr 384 ∗ m.Heap physAvail slotsAvail)) := by
  prove_flat16_tail8 dropGlueSortedSet16Atom, 4, lsl2_cap_toNat, ven_sorted16

set_option maxHeartbeats 300000 in
theorem drop_glue_sorted_set16_flat_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (basePtr : BitVec 64)
    (bss : List (List (BitVec 8))) (physAvail slotsAvail deallocSN : Nat) (hlen16 : bss.length = 16)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGlueSortedSet16Atom.id) ctx
      (dropGlueFixedSpec m.Heap basePtr 0x180
        (FlatVecSliceOwn m.Block 4 2 basePtr bss) physAvail slotsAvail (32 + deallocSN)) := by
  prove_flat16_head8 dropGlueSortedSet16Atom, 4, lsl2_cap_toNat, ven_sorted16, drop_sorted_set16_tail8

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `core::ptr::drop_glue<[Poly; 16]>` on `PolySliceOwn`. -/
theorem drop_glue_poly16_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (polys : List Poly) (physAvail slotsAvail deallocSN : Nat) (hlen : polys.length = 16)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (p : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGluePoly16Atom.id) ctx
      (dropGlueSpec m.Heap ptr 0x180
        (PolySliceOwn m.Block ptr .full polys) physAvail slotsAvail (32 + deallocSN)) := by
  rw [polySliceOwn_eq_flatVecSliceOwn]
  exact dropGlue_of_fixed (drop_glue_poly16_flat_fixed_ok m ptr _ physAvail slotsAvail deallocSN
    (by simp [hlen]) hpl hctx hdealloc_ok)

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `core::ptr::drop_glue<[Poly; 16]>` on `PointSliceOwn`. -/
theorem drop_glue_point16_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (pts : List Point) (physAvail slotsAvail deallocSN : Nat) (hlen : pts.length = 16)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (p : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGluePoly16Atom.id) ctx
      (dropGlueSpec m.Heap ptr 0x180
        (PointSliceOwn m.Block ptr .full pts) physAvail slotsAvail (32 + deallocSN)) := by
  rw [pointSliceOwn_eq_flatVecSliceOwn]
  exact dropGlue_of_fixed (drop_glue_poly16_flat_fixed_ok m ptr _ physAvail slotsAvail deallocSN
    (by simp [hlen]) hpl hctx hdealloc_ok)

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `core::ptr::drop_glue<[SortedSet<Pt>; 16]>`. -/
theorem drop_glue_sorted_set16_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (pts : List SortedSetPt) (physAvail slotsAvail deallocSN : Nat) (hlen : pts.length = 16)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (p : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGlueSortedSet16Atom.id) ctx
      (dropGlueSpec m.Heap ptr 0x180
        (SortedSetSliceOwn m.Block ptr .full pts) physAvail slotsAvail (32 + deallocSN)) := by
  rw [sortedSetSliceOwn_eq_flatVecSliceOwn]
  exact dropGlue_of_fixed (drop_glue_sorted_set16_flat_fixed_ok m ptr _ physAvail slotsAvail deallocSN
    (by simp [hlen]) hpl hctx hdealloc_ok)

/-! ## 2. `PolyEncoder` & `PolyDecoder` Decomposition Helpers -/

private theorem enc_arm_to_flat16 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (tag idx : BitVec 32) {pad0 pad1 : List (BitVec 8)} (hp0 : pad0.length = 4) (hp1 : pad1.length = 4)
    (bss : List (List (BitVec 8))) :
    (ptsTo (ptr + 4#64) .full pad0 ∗ ptsToU32 (ptr + 0x188#64) .full idx ∗
      ptsTo (ptr + 0x18c#64) .full pad1 ∗ ⌜bss.length = 16⌝ ∗
      ptsToU32 ptr .full tag ∗ FlatVecSliceOwn block 2 2 (ptr + 8#64) bss) ⊢
      |==> ∃ₛ bss' : List (List (BitVec 8)),
        ⌜bss'.length = 16⌝ ∗ ptsToUninit ptr 8 ∗
        FlatVecSliceOwn block 2 2 (ptr + 8#64) bss' ∗ ptsToUninit (ptr + 0x188#64) 8 := by
  let sl := FlatVecSliceOwn block 2 2 (ptr + 8#64) bss
  have h18c : ptr + 0x18c#64 = (ptr + 0x188#64) + 4#64 := by rw [BitVec.add_assoc]; rfl
  have hhi := pair_u32_pad4_to_uninit8 (ptr + 0x188#64) idx pad1 hp1; rw [← h18c] at hhi
  have hp : (ptsTo (ptr + 4#64) .full pad0 ∗ ptsToU32 (ptr + 0x188#64) .full idx ∗
      ptsTo (ptr + 0x18c#64) .full pad1 ∗ ⌜bss.length = 16⌝ ∗ ptsToU32 ptr .full tag ∗ sl) ⊢
      (⌜bss.length = 16⌝ ∗ (((ptsToU32 ptr .full tag ∗ ptsTo (ptr + 4#64) .full pad0) ∗
        (ptsToU32 (ptr + 0x188#64) .full idx ∗ ptsTo (ptr + 0x18c#64) .full pad1)) ∗ sl)) := by
    dsimp only [sl]; sep_perm
  refine Entails.trans hp (pure_sepConj_elim_left fun hlen => ?_)
  have hlo := pair_u32_pad4_to_uninit8 ptr tag pad0 hp0
  refine Entails.trans
    (Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono_left _ hlo)
      (Entails.trans (sepConj_mono_right _ hhi) (bupd_sepConj _ _)))) (bupd_frame_r _ sl))
    (bupd_mono (Entails.trans ?_
      (sepExists_intro (fun bss' => ⌜bss'.length = 16⌝ ∗ ptsToUninit ptr 8 ∗
        FlatVecSliceOwn block 2 2 (ptr + 8#64) bss' ∗ ptsToUninit (ptr + 0x188#64) 8) bss)))
  exact pure_sepConj_intro_left hlen (by dsimp only [sl]; sep_perm)

theorem polyEncoderOwn_to_flat16 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) :
    PolyEncoderOwn block ptr .full enc ⊢
      |==> ∃ₛ bss : List (List (BitVec 8)),
        ⌜bss.length = 16⌝ ∗ ptsToUninit ptr 8 ∗
        FlatVecSliceOwn block 2 2 (ptr + 8#64) bss ∗ ptsToUninit (ptr + 0x188#64) 8 := by
  unfold PolyEncoderOwn
  apply sepExists_elim; intro pad0; apply sepExists_elim; intro pad1
  apply pure_sepConj_elim_left; intro ⟨_, hp0, hp1⟩
  cases enc.s with
  | points pts =>
    dsimp only
    rw [pointSliceOwn_eq_flatVecSliceOwn, ← List.length_map (fun p : Point => gf16ListLeBytes p.value)]
    exact enc_arm_to_flat16 block ptr 0#32 enc.idx hp0 hp1 _
  | polys polys =>
    dsimp only
    rw [polySliceOwn_eq_flatVecSliceOwn, ← List.length_map (fun p : Poly => gf16ListLeBytes p.coefficients)]
    exact enc_arm_to_flat16 block ptr 1#32 enc.idx hp0 hp1 _

theorem polyDecoderOwn_to_flat16 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dec : PolyDecoder) :
    PolyDecoderOwn block ptr .full dec ⊢
      |==> ∃ₛ bss : List (List (BitVec 8)),
        ⌜bss.length = 16⌝ ∗ FlatVecSliceOwn block 4 2 ptr bss ∗ ptsToUninit (ptr + 0x180#64) 16 := by
  unfold PolyDecoderOwn
  apply sepExists_elim; intro pad; apply pure_sepConj_elim_left; intro ⟨_, hlen, _, hpad⟩
  rw [sortedSetSliceOwn_eq_flatVecSliceOwn]
  have h188 : ptr + 0x188#64 = (ptr + 0x180#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  have h189 : ptr + 0x189#64 = (ptr + 0x180#64) + 9#64 := by rw [BitVec.add_assoc]; rfl
  have htail := decoder_tail16_to_uninit (ptr + 0x180#64)
    (BitVec.ofNat 64 dec.ptsNeeded) (if dec.isComplete then 1#8 else 0#8) pad hpad
  rw [← h188, ← h189] at htail
  let bss := dec.pts.map fun s => ptListLeBytes s.vec
  let sl := FlatVecSliceOwn block 4 2 ptr bss
  refine Entails.trans (by dsimp only [sl, bss]; sep_perm)
    (Entails.trans (Entails.trans (sepConj_mono_right sl htail) (bupd_frame_l sl _))
      (bupd_mono (Entails.trans ?_
        (sepExists_intro (fun bss' => ⌜bss'.length = 16⌝ ∗ FlatVecSliceOwn block 4 2 ptr bss' ∗
          ptsToUninit (ptr + 0x180#64) 16) bss))))
  exact pure_sepConj_intro_left (by simp [bss, hlen]) Entails.rfl

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `core::ptr::drop_glue<PolyEncoder>` (`0x190 = 400` B). -/
theorem drop_glue_poly_encoder_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail deallocSN : Nat)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (p : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGluePolyEncoderAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x190
        (PolyEncoderOwn m.Block ptr .full enc) physAvail slotsAvail (32 + deallocSN)) := by
  apply dropGlue_of_fixed
  have hcode : ctx ⊢ CodeAtomLoaded dropGluePolyEncoderAtom pl :=
    Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have _hven := hpl.ven_poly_enc
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [dropGlueFixedSpec, dropGlueSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hbnd400⟩ => ?_
  subst hx0; set encPtr := rb.x0
  have hsplit_post : ptsToUninit encPtr 0x190 =
      (ptsToUninit encPtr 8 ∗ (ptsToUninit (encPtr + 8#64) 0x180 ∗ ptsToUninit (encPtr + 0x188#64) 8)) := by
    have ha392 : encPtr + 0x188#64 = (encPtr + 8#64) + BitVec.ofNat 64 0x180 := by rw [BitVec.add_assoc]; rfl
    rw [ha392, ← ptsToUninit_add (by decide : 0x180 + 8 ≤ 2 ^ 64),
      show encPtr + 8#64 = encPtr + BitVec.ofNat 64 8 from rfl,
      ← ptsToUninit_add (by decide : 8 + (0x180 + 8) ≤ 2 ^ 64)]
  rw [hsplit_post]
  refine Reaches.bupd_left
    (Q := (∃ₛ bss, ⌜bss.length = 16⌝ ∗ ptsToUninit encPtr 8 ∗
        FlatVecSliceOwn m.Block 2 2 (encPtr + 8#64) bss ∗ ptsToUninit (encPtr + 0x188#64) 8) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + deallocSN) ∗ m.Heap physAvail slotsAvail))
    (by sep_rw [polyEncoderOwn_to_flat16 m.Block encPtr enc]; sep_frame) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bss => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun hbss16 => ?_
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + deallocSN) ∗ m.Heap physAvail slotsAvail ∗
      ptsToUninit encPtr 8 ∗ ptsToUninit (encPtr + 0x188#64) 8 ∗
      FlatVecSliceOwn m.Block 2 2 (encPtr + 8#64) bss) (by sep_perm) ?_
  sym_steps to 0x04
  sym_call (drop_glue_poly16_flat_fixed_ok m (encPtr + 8#64) bss physAvail slotsAvail deallocSN
    hbss16 hpl hctx hdealloc_ok)

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `core::ptr::drop_glue<PolyEncoder>` on `PolyEncoderTag64Own`. -/
theorem drop_glue_poly_encoder_tag64_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail deallocSN : Nat)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (p : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGluePolyEncoderAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x190
        (PolyEncoderTag64Own m.Block ptr .full enc) physAvail slotsAvail (32 + deallocSN)) := by
  refine AbiCallOk.conseq
    (spec := dropGlueSpec m.Heap ptr 0x190
      (PolyEncoderOwn m.Block ptr .full enc) physAvail slotsAvail (32 + deallocSN))
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => Entails.rfl)
    (drop_glue_poly_encoder_ok m ptr enc physAvail slotsAvail deallocSN hpl hctx hdealloc_ok)
  exact sepConj_mono_right _
    (sepConj_mono_left _ (polyEncoderTag64Own_entails_polyEncoderOwn m.Block ptr .full enc))

/-! ## 3. Shared `DropSliceReady m.Block 1` Helpers & Runtime `Unchunked` Drop Glues -/

theorem bvec2_to_slice {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (p : BitVec 64) (v0 v1 : List (BitVec 8)) :
    (SpqrByteVecOwn m.Block p .full v0 ∗ SpqrByteVecOwn m.Block (p + 24#64) .full v1) ⊢
      |==> DropSliceReady m.Block 1 p 2 := by
  simpa [SpqrByteVecSliceOwn, sepConj_emp] using byteVecSliceOwn_to_dropSliceReady m p [v0, v1]

theorem bvec3_to_slice {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (p : BitVec 64) (v0 v1 v2 : List (BitVec 8)) :
    (SpqrByteVecOwn m.Block p .full v0 ∗ SpqrByteVecOwn m.Block (p + 24#64) .full v1 ∗
      SpqrByteVecOwn m.Block (p + 48#64) .full v2) ⊢ |==> DropSliceReady m.Block 1 p 3 := by
  have ha48 : (p + 24#64) + 24#64 = p + 48#64 := by rw [BitVec.add_assoc]; rfl
  simpa [SpqrByteVecSliceOwn, ha48, sepConj_emp, sepConj_assoc] using
    byteVecSliceOwn_to_dropSliceReady m p [v0, v1, v2]

theorem bvec4_to_slice {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (p : BitVec 64) (v0 v1 v2 v3 : List (BitVec 8)) :
    (SpqrByteVecOwn m.Block p .full v0 ∗ SpqrByteVecOwn m.Block (p + 24#64) .full v1 ∗
      SpqrByteVecOwn m.Block (p + 48#64) .full v2 ∗ SpqrByteVecOwn m.Block (p + 72#64) .full v3) ⊢
      |==> DropSliceReady m.Block 1 p 4 := by
  have ha48 : (p + 24#64) + 24#64 = p + 48#64 := by rw [BitVec.add_assoc]; rfl
  have ha72 : (p + 48#64) + 24#64 = p + 72#64 := by rw [BitVec.add_assoc]; rfl
  simpa [SpqrByteVecSliceOwn, ha48, ha72, sepConj_emp, sepConj_assoc] using
    byteVecSliceOwn_to_dropSliceReady m p [v0, v1, v2, v3]

theorem bvec5_to_slice {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (p : BitVec 64) (v0 v1 v2 v3 v4 : List (BitVec 8)) :
    (SpqrByteVecOwn m.Block p .full v0 ∗ SpqrByteVecOwn m.Block (p + 24#64) .full v1 ∗
      SpqrByteVecOwn m.Block (p + 48#64) .full v2 ∗ SpqrByteVecOwn m.Block (p + 72#64) .full v3 ∗
      SpqrByteVecOwn m.Block (p + 96#64) .full v4) ⊢ |==> DropSliceReady m.Block 1 p 5 := by
  have ha48 : (p + 24#64) + 24#64 = p + 48#64 := by rw [BitVec.add_assoc]; rfl
  have ha72 : (p + 48#64) + 24#64 = p + 72#64 := by rw [BitVec.add_assoc]; rfl
  have ha96 : (p + 72#64) + 24#64 = p + 96#64 := by rw [BitVec.add_assoc]; rfl
  simpa [SpqrByteVecSliceOwn, ha48, ha72, ha96, sepConj_emp, sepConj_assoc] using
    byteVecSliceOwn_to_dropSliceReady m p [v0, v1, v2, v3, v4]

set_option hygiene false in
macro "step_base_slot0" atomIdent:ident "," remLit:num "," hvenFn:ident : tactic =>
  `(tactic| (
    suffices hslot1 : ∀ rb_next : MachineRegs, CalleeSavedPreserved rb_frame rb_next →
        Reaches onExit (pl.atomAddr ($atomIdent).id + 0x24#64)
          (ctx ∗ regsOwn rb_next ∗ stackSlots ∗ ptsToUninit basePtr 24 ∗
            DropSliceReady m.Block 1 (basePtr + BitVec.ofNat 64 24) $remLit ∗
            (tailFixed ∗ m.Heap physAvail slotsAvail)) postGoal by
      refine unpack_dropSlotReady5 fun cap bufPtr lenWord _h24 hcap63 _hreq63 hne => ?_
      sym_steps; sym_branch hcbz
      · have hc0 : cap = 0 := (cap_ofNat64_eq_zero_iff hcap63).mp hcbz
        subst hc0; simp only [↓reduceIte, emp_sepConj]
        refine join_slot_bupd (by prove_cs) hslot1 ?_
        sep_rw [merge_slot_uninit basePtr basePtr 0#64 bufPtr lenWord 0 24 (by simp) rfl (by omega)]
        sep_frame
      · have hc0 : cap ≠ 0 := by rintro rfl; simp at hcbz
        simp only [hc0, ↓reduceIte, Nat.mul_one]
        have _hv : pl.veneerAt ($atomIdent).id 0x20 = none := $hvenFn 0x20 (by decide)
        dsimp only [stackSlots]; sym_steps
        sym_call (dealloc_no_refund_ok m bufPtr cap physAvail slotsAvail deallocSN hdealloc_ok)
        refine join_slot_bupd (by prove_cs) hslot1 ?_
        dsimp only [stackSlots]
        sep_rw [merge_slot_uninit basePtr basePtr (BitVec.ofNat 64 cap) bufPtr lenWord
          0 24 (by simp) rfl (by omega)]
        sep_frame))

set_option hygiene false in
macro "step_base_mid" atomIdent:ident "," doneOff:num "," nextOff:num "," remLit:num ","
    nextPc:num "," venOff:num "," hvenFn:ident : tactic =>
  `(tactic| (
    suffices hnext : ∀ rb_next : MachineRegs, CalleeSavedPreserved rb_frame rb_next →
        Reaches onExit (pl.atomAddr ($atomIdent).id + BitVec.ofNat 64 $nextPc)
          (ctx ∗ regsOwn rb_next ∗ stackSlots ∗ ptsToUninit basePtr $nextOff ∗
            DropSliceReady m.Block 1 (basePtr + BitVec.ofNat 64 $nextOff) $remLit ∗
            (tailFixed ∗ m.Heap physAvail slotsAvail)) postGoal by
      intro rb_cur hcs_cur; rw [← callee_saved_regs_eq hcs_cur]
      refine unpack_dropSlotReady5 fun cap bufPtr lenWord _h24 hcap63 _hreq63 hne => ?_
      have hnext_addr : (basePtr + BitVec.ofNat 64 $doneOff) + 24#64 =
          basePtr + BitVec.ofNat 64 $nextOff := by rw [BitVec.add_assoc]; rfl
      rw [hnext_addr]; sym_steps; sym_branch hcbz
      · have hc0 : cap = 0 := (cap_ofNat64_eq_zero_iff hcap63).mp hcbz
        subst hc0; simp only [↓reduceIte, emp_sepConj]
        refine join_slot_bupd (by prove_cs) hnext ?_
        sep_rw [merge_slot_uninit basePtr (basePtr + BitVec.ofNat 64 $doneOff) 0#64
          bufPtr lenWord $doneOff $nextOff rfl (by decide) (by omega)]
        sep_frame
      · have hc0 : cap ≠ 0 := by rintro rfl; simp at hcbz
        simp only [hc0, ↓reduceIte, Nat.mul_one]
        have _hv : pl.veneerAt ($atomIdent).id $venOff = none := $hvenFn $venOff (by decide)
        dsimp only [stackSlots]; sym_steps
        sym_call (dealloc_no_refund_ok m bufPtr cap physAvail slotsAvail deallocSN hdealloc_ok)
        refine join_slot_bupd (by prove_cs) hnext ?_
        dsimp only [stackSlots]
        sep_rw [merge_slot_uninit basePtr (basePtr + BitVec.ofNat 64 $doneOff) (BitVec.ofNat 64 cap)
          bufPtr lenWord $doneOff $nextOff rfl (by decide) (by omega)]
        sep_frame))

set_option hygiene false in
local macro "finish_base_tail" atomIdent:ident "," lastOff:num "," endOff:num ","
    venTail:num "," hvenFn:ident : tactic =>
  `(tactic| (
    intro rbL hcsL; rw [← callee_saved_regs_eq hcsL]
    refine unpack_dropSlotReady5 fun capL bufPtrL lenWordL _h24 hcapL _hreqL hneL => ?_
    have hd0 : DropSliceReady m.Block 1 ((basePtr + BitVec.ofNat 64 $lastOff) + 24#64) 0 = emp := rfl
    rw [hd0, emp_sepConj]; dsimp only [stackSlots]; sym_steps; sym_branch hcbzL
    · have hcL : capL = 0 := (cap_ofNat64_eq_zero_iff hcapL).mp hcbzL
      subst hcL; simp only [↓reduceIte, emp_sepConj]; sym_steps
      refine bupd_rest (stackSlots ∗ ptsToUninit basePtr $endOff ∗ (tailFixed ∗ m.Heap physAvail slotsAvail))
        (by dsimp only [stackSlots]
            sep_rw [merge_slot_uninit basePtr (basePtr + BitVec.ofNat 64 $lastOff) 0#64
              bufPtrL lenWordL $lastOff $endOff rfl (by decide) (by omega)]
            sep_frame) ?_
      dsimp only [stackSlots, tailFixed, postGoal]; rw [hsplit]; sym_stack_free; sym_ret
    · have hcL : capL ≠ 0 := by rintro rfl; simp at hcbzL
      simp only [hcL, ↓reduceIte, Nat.mul_one]
      have _hvL : pl.veneerAt ($atomIdent).id $venTail = none := $hvenFn $venTail (by decide)
      sym_steps to $venTail
      refine bupd_rest
        (stackSlots ∗ ptsToUninit bufPtrL capL ∗ m.Block bufPtrL capL ∗
          ptsToUninit basePtr $endOff ∗ (tailFixed ∗ m.Heap physAvail slotsAvail))
        (by dsimp only [stackSlots]
            sep_rw [merge_slot_uninit basePtr (basePtr + BitVec.ofNat 64 $lastOff)
              (BitVec.ofNat 64 capL) bufPtrL lenWordL $lastOff $endOff rfl (by decide) (by omega)]
            sep_frame) ?_
      dsimp only [stackSlots, tailFixed, postGoal]; rw [hsplit]; sym_stack_free
      sym_call (dealloc_no_refund_ok m bufPtrL capL physAvail slotsAvail deallocSN hdealloc_ok) <;>
        sep_frame))

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `unchunked::send_ek::EkSent` (`0x50 = 80` B). -/
theorem drop_glue_unchunked_ek_sent_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (u : EkSent (spqrAuthApi F))
    (physAvail slotsAvail deallocSN : Nat)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (p : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGlueUnchunkedEkSentAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x50
        (UnchunkedEkSentOwn m.Block ptr .full u) physAvail slotsAvail (32 + deallocSN)) := by
  apply dropGlue_of_fixed
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueUnchunkedEkSentAtom pl :=
    Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hven_fn := hpl.ven_uc_ek_sent
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [dropGlueFixedSpec, dropGlueSpec, UnchunkedEkSentOwn, AuthenticatorOwn]
  refine reaches_pull_pure_4 fun ⟨hx0, hbnd80⟩ => ?_
  subst hx0; set basePtr := rb.x0
  have hsplit : ptsToUninit basePtr 0x50 = (ptsToUninit basePtr 72 ∗ ptsToUninit (basePtr + 72#64) 8) := by
    rw [show basePtr + 72#64 = basePtr + BitVec.ofNat 64 72 from rfl,
      ← ptsToUninit_add (by decide : 72 + 8 ≤ 2 ^ 64)]
  set postGoal : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp (32 + deallocSN) ∗
      (ptsToUninit basePtr 0x50 ∗ m.Heap physAvail slotsAvail)
  sym_open_inv
  refine Reaches.bupd_left
    (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + deallocSN) ∗
      ptsToUninit basePtr 0 ∗ DropSliceReady m.Block 1 basePtr 3 ∗
      (ptsToUninit (basePtr + 72#64) 8 ∗ m.Heap physAvail slotsAvail))
    (by rw [ptsToUninit_zero basePtr]
        sep_rw [bvec3_to_slice m basePtr u.auth.rootKey u.auth.macKey u.dk,
          ptsTo_uninit_of_full (basePtr + 72#64) (leBytes64 u.epoch)]; sep_frame) ?_
  sym_stack_alloc 32; sym_steps to 0x0c; rw [Nat.add_sub_cancel_left]
  let rb_frame : MachineRegs := { rb with x19 := basePtr, x29 := rb.sp - 32#64, sp := rb.sp - 32#64 }
  let stackSlots : SepProp :=
    ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x19) ∗
    ptsToUninit (rb.sp - 32#64 + 16#64 + 8#64) 8 ∗ StackBelow (rb.sp - 32#64) deallocSN
  let tailFixed : SepProp := ptsToUninit (basePtr + 72#64) 8
  refine fold_stackSlots4 ?_
  change Reaches onExit _ (ctx ∗ regsOwn _ ∗ stackSlots ∗ ptsToUninit basePtr 0 ∗
    DropSliceReady m.Block 1 basePtr 3 ∗ (tailFixed ∗ m.Heap physAvail slotsAvail)) postGoal
  step_base_slot0 dropGlueUnchunkedEkSentAtom, 2, hven_fn
  step_base_mid dropGlueUnchunkedEkSentAtom, 24, 48, 1, 0x38, 0x34, hven_fn
  finish_base_tail dropGlueUnchunkedEkSentAtom, 48, 72, 0x50, hven_fn

/-- Shared 5-`Vec<u8>` + `u64` contract (`0x80 = 128` B) for `dropGlueUnchunkedCt1SentAtom`. -/
theorem drop_glue_unchunked_5vec_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (v0 v1 v2 v3 v4 : List (BitVec 8)) (epoch : BitVec 64) (physAvail slotsAvail deallocSN : Nat)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (p : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGlueUnchunkedCt1SentAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x80
        (SpqrByteVecOwn m.Block ptr .full v0 ∗ SpqrByteVecOwn m.Block (ptr + 24#64) .full v1 ∗
          SpqrByteVecOwn m.Block (ptr + 0x30#64) .full v2 ∗
          SpqrByteVecOwn m.Block (ptr + 0x48#64) .full v3 ∗
          SpqrByteVecOwn m.Block (ptr + 0x60#64) .full v4 ∗
          ptsToU64 (ptr + 0x78#64) .full epoch)
        physAvail slotsAvail (32 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropGlueUnchunkedCt1SentAtom pl :=
    Entails.trans hctx (by unfold ProtoDropCodeCtx; sep_cancel)
  have hven_fn := hpl.ven_uc_ct1_sent
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [dropGlueFixedSpec, dropGlueSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hbnd128⟩ => ?_
  subst hx0; set basePtr := rb.x0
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
        sep_rw [bvec5_to_slice m basePtr v0 v1 v2 v3 v4,
          ptsTo_uninit_of_full (basePtr + 120#64) (leBytes64 epoch)]; sep_frame) ?_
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
  step_base_slot0 dropGlueUnchunkedCt1SentAtom, 4, hven_fn
  step_base_mid dropGlueUnchunkedCt1SentAtom, 24, 48, 3, 0x38, 0x34, hven_fn
  step_base_mid dropGlueUnchunkedCt1SentAtom, 48, 72, 2, 0x4c, 0x48, hven_fn
  step_base_mid dropGlueUnchunkedCt1SentAtom, 72, 96, 1, 0x60, 0x5c, hven_fn
  finish_base_tail dropGlueUnchunkedCt1SentAtom, 96, 120, 0x78, hven_fn

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `unchunked::send_ct::Ct1Sent` (`0x80 = 128` B). -/
theorem drop_glue_unchunked_ct1_sent_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (u : Ct1Sent (spqrAuthApi F))
    (physAvail slotsAvail deallocSN : Nat)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (p : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGlueUnchunkedCt1SentAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x80
        (UnchunkedCt1SentOwn m.Block ptr .full u) physAvail slotsAvail (32 + deallocSN)) := by
  have h5 := drop_glue_unchunked_5vec_fixed_ok m ptr u.auth.rootKey u.auth.macKey u.hdr u.es u.ct1
    u.epoch physAvail slotsAvail deallocSN hpl hctx hdealloc_ok
  apply dropGlue_of_fixed
  refine AbiCallOk.conseq (spec := dropGlueFixedSpec m.Heap ptr 0x80
    (SpqrByteVecOwn m.Block ptr .full u.auth.rootKey ∗ SpqrByteVecOwn m.Block (ptr + 24#64) .full u.auth.macKey ∗
      SpqrByteVecOwn m.Block (ptr + 0x30#64) .full u.hdr ∗ SpqrByteVecOwn m.Block (ptr + 0x48#64) .full u.es ∗
      SpqrByteVecOwn m.Block (ptr + 0x60#64) .full u.ct1 ∗ ptsToU64 (ptr + 0x78#64) .full u.epoch)
    physAvail slotsAvail (32 + deallocSN)) (Nat.le_refl _) (fun _ => ?_) (fun _ _ => Entails.rfl) h5
  dsimp only [dropGlueFixedSpec, dropGlueSpec, UnchunkedCt1SentOwn, AuthenticatorOwn]
  refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
  apply pure_sepConj_elim_left; intro _; rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro _; sep_perm

/-- Verified `AbiCallOk` (`dropGlueSpec`) for `unchunked::send_ct::Ct1SentEkReceived` (`0x80 = 128` B). -/
theorem drop_glue_unchunked_ct1_sent_ek_received_ok {F : ShaCompress}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (u : Ct1SentEkReceived (spqrAuthApi F))
    (physAvail slotsAvail deallocSN : Nat)
    (hpl : ProtoDropPlacement pl) (hctx : ctx ⊢ ProtoDropCodeCtx pl)
    (hdealloc_ok : ∀ (p : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGlueUnchunkedCt1SentAtom.id) ctx
      (dropGlueSpec m.Heap ptr 0x80
        (UnchunkedCt1SentEkReceivedOwn m.Block ptr .full u) physAvail slotsAvail (32 + deallocSN)) := by
  have h5 := drop_glue_unchunked_5vec_fixed_ok m ptr u.auth.rootKey u.auth.macKey u.es u.ek u.ct1
    u.epoch physAvail slotsAvail deallocSN hpl hctx hdealloc_ok
  apply dropGlue_of_fixed
  refine AbiCallOk.conseq (spec := dropGlueFixedSpec m.Heap ptr 0x80
    (SpqrByteVecOwn m.Block ptr .full u.auth.rootKey ∗ SpqrByteVecOwn m.Block (ptr + 24#64) .full u.auth.macKey ∗
      SpqrByteVecOwn m.Block (ptr + 0x30#64) .full u.es ∗ SpqrByteVecOwn m.Block (ptr + 0x48#64) .full u.ek ∗
      SpqrByteVecOwn m.Block (ptr + 0x60#64) .full u.ct1 ∗ ptsToU64 (ptr + 0x78#64) .full u.epoch)
    physAvail slotsAvail (32 + deallocSN)) (Nat.le_refl _) (fun _ => ?_) (fun _ _ => Entails.rfl) h5
  dsimp only [dropGlueFixedSpec, dropGlueSpec, UnchunkedCt1SentEkReceivedOwn, AuthenticatorOwn]
  refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
  apply pure_sepConj_elim_left; intro _; rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro _; sep_perm

end LibsignalBinary.Proofs.Spqr.ProtoDropStates
