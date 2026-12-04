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
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.PolyDropBase
import LibsignalBinary.Proofs.Spqr.PolyDrop16
import LibsignalBinary.Proofs.Spqr.ProtoDropBase

/-!
# `libsignal_cli_ratchet` `PolyDecoder` & `PolyEncoder` Drop Glues (`Cli.SpqrSendDropPoly`)

Proves `0-sorry` `AbiCallOk` contracts in [LibsignalBinary](../../../README.md)
for the 16-way polynomial
`CliAtoms` `drop_glue` functions:
1. `dropPolyDecoderAtom` (`105i`: `drop_in_place<PolyDecoder>`), transferred via `rebindPlSym` from
   the byte+reloc-identical `Spqr.PolyDrop16.drop_glue_sorted_set16_atom_ok`,
2. `dropPolyEncoderAtom` (`105i`: `drop_in_place<PolyEncoder>` on `PolyEncoderOwn` & `PolyEncoderTag64Own`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendDropPoly

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_elim sepExists_sepConj_left
  bupd_mono bupd_frame_l bupd_frame_r
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open Carbon.ObjLink (
  LinkPlacement CodeAtomLoaded rebindPlSym rebindPlSym_atomAddr_self codeAtomLoaded_rebindSym
)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (Point Poly SortedSetPt PolyEncoder PolyDecoder)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  dropPolyDecoderAtom dropPolyEncoderAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  gf16ListLeBytes SortedSetSliceOwn PolyEncoderOwn PolyDecoderOwn reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  PolyEncoderTag64Own polyEncoderTag64Own_entails_polyEncoderOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  DeallocOk freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  dropGlueFixedSpec FlatVecSliceOwn polySliceOwn_eq_flatVecSliceOwn pointSliceOwn_eq_flatVecSliceOwn
  DropSliceReady flatVecSliceOwn_to_dropSliceReady
  merge_slot_uninit pair_u32_pad4_to_uninit8 unpack_dropSlotReady5
  fold_stackSlots4 join_slot_bupd bupd_rest
  cap_ofNat64_eq_zero_iff callee_saved_regs_eq lsl1_cap_toNat
)
open LibsignalBinary.Proofs.Spqr.PolyBase (dropGlueSortedSet16Atom)
open LibsignalBinary.Proofs.Spqr.PolyDrop16 (drop_glue_sorted_set16_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDropBase (decoder_tail16_to_uninit)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-! ## 1. `drop_in_place<PolyDecoder>` (`dropPolyDecoderAtom`, `105i`, Clone Transfer) -/

private theorem drop_poly_decoder_bytes_eq :
    dropPolyDecoderAtom.bytes = dropGlueSortedSet16Atom.bytes := by decide +kernel

private theorem sortedSetSliceOwn_eq_spqr (block : BitVec 64 → Nat → SepProp) :
    ∀ (basePtr : BitVec 64) (sets : List SortedSetPt),
      SortedSetSliceOwn block basePtr .full sets =
        LibsignalBinary.Proofs.Spqr.Defs.SortedSetSliceOwn block basePtr .full sets
  | _, [] => rfl
  | p, _ :: rest => congrArg (_ ∗ ·) (sortedSetSliceOwn_eq_spqr block (p + 24#64) rest)

/-- Fixed-budget `AbiCallOk` contract for `drop_glue<PolyDecoder>` (`0x190 = 400` B), transferred
from the byte+reloc-identical `Spqr.PolyDrop16.drop_glue_sorted_set16_atom_ok`. -/
theorem drop_poly_decoder_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (dec : PolyDecoder) (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropPolyDecoderAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x190
        (PolyDecoderOwn m.Block ptr .full dec) physAvail slotsAvail (32 + deallocSN)) := by
  let pl' := rebindPlSym pl dropPolyDecoderAtom.id dropGlueSortedSet16Atom.id
  have hcode : ctx ⊢ CodeAtomLoaded dropPolyDecoderAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  have hcode' : ctx ⊢ CodeAtomLoaded dropGlueSortedSet16Atom pl' :=
    Entails.trans hcode (codeAtomLoaded_rebindSym (hbytes := drop_poly_decoder_bytes_eq) (hrelocs := by decide))
  have hpl' : LibsignalBinary.Proofs.Spqr.PolyDropBase.SpqrDropPlacement pl' := by
    refine ⟨fun off _ => ?_, ?_, fun off _ => ?_, fun off _ => ?_⟩ <;>
      dsimp only [pl', rebindPlSym] <;> (try split) <;> exact hpl.no_veneers _ _
  let m' : MallocngIface onExit pl' := { m with }
  have hbase := drop_glue_sorted_set16_atom_ok (pl := pl') m' ptr dec.pts physAvail slotsAvail deallocSN
    hpl' hcode' hdealloc
  rw [rebindPlSym_atomAddr_self] at hbase
  have hframe := AbiCallOk.frame (ptsToUninit (ptr + 0x180#64) 16) hbase
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [dropGlueFixedSpec]
  refine reaches_pull_pure_4 fun hx0 => ?_; subst hx0
  sym_open_inv [PolyDecoderOwn] as ⟨pad, hbnd, hlen, _, hpad⟩
  have h188 : rb.x0 + 0x188#64 = (rb.x0 + 0x180#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  have h189 : rb.x0 + 0x189#64 = (rb.x0 + 0x180#64) + 9#64 := by rw [BitVec.add_assoc]; rfl
  have htail := decoder_tail16_to_uninit (rb.x0 + 0x180#64)
    (BitVec.ofNat 64 dec.ptsNeeded) (if dec.isComplete then 1#8 else 0#8) pad hpad
  rw [← h188, ← h189] at htail
  have hsplit : ptsToUninit rb.x0 0x190 = (ptsToUninit rb.x0 384 ∗ ptsToUninit (rb.x0 + 0x180#64) 16) := by
    rw [show rb.x0 + 0x180#64 = rb.x0 + BitVec.ofNat 64 384 from rfl,
      ← ptsToUninit_add (by decide : 384 + 16 ≤ 2 ^ 64)]
  refine Reaches.bupd_left
    (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + deallocSN) ∗
      ((⌜rb.x0 = rb.x0 ∧ rb.x0.toNat + 384 ≤ 2 ^ 64 ∧ dec.pts.length = 16⌝ ∗
        LibsignalBinary.Proofs.Spqr.Defs.SortedSetSliceOwn m'.Block rb.x0 .full dec.pts ∗
        m'.Heap physAvail slotsAvail) ∗ ptsToUninit (rb.x0 + 0x180#64) 16)) ?_ ?_
  · rw [← sortedSetSliceOwn_eq_spqr]
    sep_rw [htail]
    refine Entails.trans ?_ (Carbon.bupd_intro _)
    dsimp only [m']
    refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + deallocSN) ∗
        ((SortedSetSliceOwn m.Block rb.x0 .full dec.pts ∗ m.Heap physAvail slotsAvail) ∗
          ptsToUninit (rb.x0 + 0x180#64) 16)) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, by omega, hlen⟩ Entails.rfl))))
  · refine Reaches.mono_post (fun pc' => ?_) (hframe rb (32 + deallocSN) hsp (Nat.le_refl _))
    apply sepConj_mono_right; apply Carbon.sepExists_mono; intro rb'
    apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
    dsimp only [Carbon.AbiSpec.frame, m']; rw [hsplit]; sep_perm

/-! ## 2. `drop_in_place<PolyEncoder>` (`dropPolyEncoderAtom`, `105i`) -/

@[local simp]
private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  simp [Carbon.Pure.readSlice, leBytes64]

@[local simp]
private theorem word64OfBytesLE_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

set_option hygiene false in
local macro "prove_cs" : tactic =>
  `(tactic| (
    repeat (cases ‹CalleeSavedPreserved _ _›)
    constructor <;> first | rfl | (try dsimp only [rb_frame] at *; simp only [*])))

set_option hygiene false in
local macro "join_drop_slot16" offLit:num "," nextOffLit:num "," remLit:num ","
    nextPcLit:num "," venOff:num : tactic =>
  `(tactic| (
    suffices hnext : ∀ rb_next : MachineRegs, CalleeSavedPreserved rb_frame rb_next →
        Reaches onExit (pl.atomAddr dropPolyEncoderAtom.id + BitVec.ofNat 64 $nextPcLit)
          (ctx ∗ regsOwn rb_next ∗ stackSlots ∗ ptsToUninit basePtr $nextOffLit ∗
            DropSliceReady m.Block 2 (basePtr + BitVec.ofNat 64 $nextOffLit) $remLit ∗
            (tailFixed ∗ m.Heap physAvail slotsAvail)) postGoal by
      intro rb_cur hcs_cur; rw [← callee_saved_regs_eq hcs_cur]
      refine unpack_dropSlotReady5 fun cap bufPtr lenWord _h24 hcap63 hreq63 hne => ?_
      have hnext_addr : (basePtr + BitVec.ofNat 64 $offLit) + 24#64 =
          basePtr + BitVec.ofNat 64 $nextOffLit := by rw [BitVec.add_assoc]; rfl
      rw [hnext_addr]; sym_steps; sym_branch hcbz
      · rcases (cap_ofNat64_eq_zero_iff hcap63).mp hcbz with rfl; simp only [↓reduceIte, emp_sepConj]
        refine join_slot_bupd (by prove_cs) hnext ?_
        sep_rw [merge_slot_uninit basePtr (basePtr + BitVec.ofNat 64 $offLit) 0#64
          bufPtr lenWord $offLit $nextOffLit rfl (by decide) (by omega)]; sep_frame
      · have hcap0 : cap ≠ 0 := by rintro rfl; simp at hcbz
        simp only [hcap0, ↓reduceIte]
        have _hven := hpl.no_veneers dropPolyEncoderAtom.id $venOff
        dsimp only [stackSlots]; sym_steps
        have _hlsl : _ = cap * 2 := lsl1_cap_toNat hreq63
        sym_call (dealloc_no_refund_ok m bufPtr (cap * 2) physAvail slotsAvail deallocSN hdealloc)
        refine join_slot_bupd (by prove_cs) hnext ?_
        dsimp only [stackSlots]
        sep_rw [merge_slot_uninit basePtr (basePtr + BitVec.ofNat 64 $offLit) (BitVec.ofNat 64 cap)
          bufPtr lenWord $offLit $nextOffLit rfl (by decide) (by omega)]; sep_frame))

private theorem polyEncoderOwn_unpack_hdr8 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) :
    PolyEncoderOwn block ptr .full enc ⊢
      |==> ∃ₛ w0 : BitVec 64, ∃ₛ bss : List (List (BitVec 8)),
        ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ bss.length = 16⌝ ∗
        ptsToU64 ptr .full w0 ∗
        FlatVecSliceOwn block 2 2 (ptr + 8#64) bss ∗
        ptsToUninit (ptr + 0x188#64) 8 := by
  unfold PolyEncoderOwn
  apply sepExists_elim; intro pad0; apply sepExists_elim; intro pad1
  apply pure_sepConj_elim_left; intro ⟨hbnd, hp0, hp1⟩
  obtain ⟨b4, b5, b6, b7, rfl⟩ : ∃ b4 b5 b6 b7, pad0 = [b4, b5, b6, b7] := by
    rcases pad0 with _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩ <;> simp at hp0
    exact ⟨b4, b5, b6, b7, rfl⟩
  have h18c : ptr + 0x18c#64 = (ptr + 0x188#64) + 4#64 := by rw [BitVec.add_assoc]; rfl
  have hhi := pair_u32_pad4_to_uninit8 (ptr + 0x188#64) enc.idx pad1 hp1
  rw [← h18c] at hhi
  have hmk64 : ∀ tag : BitVec 32, ∃ w0 : BitVec 64,
      (ptsToU32 ptr .full tag ∗ ptsTo (ptr + 4#64) .full [b4, b5, b6, b7]) =
        ptsToU64 ptr .full w0 := by
    intro tag
    let w0 : BitVec 64 :=
      BitVec.setWidth 64 tag ||| (BitVec.setWidth 64 b4 <<< 32) |||
      (BitVec.setWidth 64 b5 <<< 40) ||| (BitVec.setWidth 64 b6 <<< 48) ||| (BitVec.setWidth 64 b7 <<< 56)
    refine ⟨w0, ?_⟩
    have hbytes : leBytes32 tag ++ [b4, b5, b6, b7] = leBytes64 w0 := by
      dsimp only [leBytes32, leBytes64, w0]
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (apply BitVec.eq_of_getLsbD_eq; intro i hi; interval_cases i <;> simp)
    have happ := ptsTo_append (addr := ptr) (dq := .full) (bs1 := leBytes32 tag)
      (bs2 := [b4, b5, b6, b7]) (by dsimp [leBytes32]; decide)
    change (ptsTo ptr .full (leBytes32 tag) ∗ ptsTo (ptr + 4#64) .full [b4, b5, b6, b7]) =
      ptsTo ptr .full (leBytes64 w0)
    change ptsTo ptr .full (leBytes32 tag ++ [b4, b5, b6, b7]) =
      (ptsTo ptr .full (leBytes32 tag) ∗ ptsTo (ptr + 4#64) .full [b4, b5, b6, b7]) at happ
    rw [← happ, hbytes]
  suffices hbody : ∀ (tag : BitVec 32) (bss : List (List (BitVec 8))),
      (ptsTo (ptr + 4#64) .full [b4, b5, b6, b7] ∗ ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
        ptsTo (ptr + 0x18c#64) .full pad1 ∗ ⌜bss.length = 16⌝ ∗
        ptsToU32 ptr .full tag ∗ FlatVecSliceOwn block 2 2 (ptr + 8#64) bss) ⊢
      |==> ∃ₛ w0 : BitVec 64, ∃ₛ bss' : List (List (BitVec 8)),
        ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ bss'.length = 16⌝ ∗
        ptsToU64 ptr .full w0 ∗ FlatVecSliceOwn block 2 2 (ptr + 8#64) bss' ∗
        ptsToUninit (ptr + 0x188#64) 8 by
    cases enc.s with
    | points pts =>
      dsimp only; rw [pointSliceOwn_eq_flatVecSliceOwn, ← List.length_map (fun p : Point => gf16ListLeBytes p.value)]
      exact hbody 0#32 _
    | polys polys =>
      dsimp only; rw [polySliceOwn_eq_flatVecSliceOwn, ← List.length_map (fun p : Poly => gf16ListLeBytes p.coefficients)]
      exact hbody 1#32 _
  intro tag bss; obtain ⟨w0, hw0⟩ := hmk64 tag
  let sl := FlatVecSliceOwn block 2 2 (ptr + 8#64) bss
  refine Entails.trans (by dsimp only [sl]; sep_perm : _ ⊢
      ⌜bss.length = 16⌝ ∗ ((ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1) ∗
        ((ptsToU32 ptr .full tag ∗ ptsTo (ptr + 4#64) .full [b4, b5, b6, b7]) ∗ sl)))
    (pure_sepConj_elim_left fun hlen => ?_)
  rw [hw0]
  refine Entails.trans (Entails.trans (sepConj_mono_left _ hhi) (bupd_frame_r _ (ptsToU64 ptr .full w0 ∗ sl)))
    (bupd_mono (Entails.trans ?_ (sepExists_intro _ w0)))
  refine Entails.trans ?_ (sepExists_intro _ bss)
  exact pure_sepConj_intro_left ⟨hbnd, hlen⟩ (by dsimp only [sl]; sep_perm)

set_option maxHeartbeats 300000 in
private theorem drop_poly_encoder_tail8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (rb : MachineRegs)
    (basePtr : BitVec 64) (physAvail slotsAvail deallocSN : Nat)
    (hbnd400 : basePtr.toNat + 0x190 ≤ 2 ^ 64) (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bound : 32 ≤ rb.sp.toNat) (hpl : CliSpqrSendPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropPolyEncoderAtom pl) (hdealloc : DeallocOk pl ctx m deallocSN) :
    ∀ rb_next : MachineRegs,
      CalleeSavedPreserved { rb with x19 := basePtr, x29 := rb.sp - 32#64, sp := rb.sp - 32#64 } rb_next →
      Reaches onExit (pl.atomAddr dropPolyEncoderAtom.id + BitVec.ofNat 64 0xd0)
        (ctx ∗ regsOwn rb_next ∗
          (ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
            ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x19) ∗
            ptsToUninit (rb.sp - 32#64 + 16#64 + 8#64) 8 ∗ StackBelow (rb.sp - 32#64) deallocSN) ∗
          ptsToUninit basePtr 200 ∗ DropSliceReady m.Block 2 (basePtr + BitVec.ofNat 64 200) 8 ∗
          (ptsToUninit (basePtr + 0x188#64) 8 ∗ m.Heap physAvail slotsAvail))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp (32 + deallocSN) ∗
          (ptsToUninit basePtr 0x190 ∗ m.Heap physAvail slotsAvail)) := by
  have hsplit : ptsToUninit basePtr 0x190 = (ptsToUninit basePtr 392 ∗ ptsToUninit (basePtr + 0x188#64) 8) := by
    rw [show basePtr + 0x188#64 = basePtr + BitVec.ofNat 64 392 from rfl,
      ← ptsToUninit_add (by decide : 392 + 8 ≤ 2 ^ 64)]
  let rb_frame : MachineRegs := { rb with x19 := basePtr, x29 := rb.sp - 32#64, sp := rb.sp - 32#64 }
  let stackSlots : SepProp :=
    ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x19) ∗
    ptsToUninit (rb.sp - 32#64 + 16#64 + 8#64) 8 ∗ StackBelow (rb.sp - 32#64) deallocSN
  let tailFixed : SepProp := ptsToUninit (basePtr + 0x188#64) 8
  set postGoal : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp (32 + deallocSN) ∗
      (ptsToUninit basePtr 0x190 ∗ m.Heap physAvail slotsAvail)
  change ∀ rb_next : MachineRegs, CalleeSavedPreserved rb_frame rb_next →
    Reaches onExit _ (ctx ∗ regsOwn rb_next ∗ stackSlots ∗ ptsToUninit basePtr 200 ∗
      DropSliceReady m.Block 2 (basePtr + BitVec.ofNat 64 200) 8 ∗
      (tailFixed ∗ m.Heap physAvail slotsAvail)) postGoal
  join_drop_slot16 200, 224, 7, 0xe8, 0xe4
  join_drop_slot16 224, 248, 6, 0x100, 0xfc
  join_drop_slot16 248, 272, 5, 0x118, 0x114
  join_drop_slot16 272, 296, 4, 0x130, 0x12c
  join_drop_slot16 296, 320, 3, 0x148, 0x144
  join_drop_slot16 320, 344, 2, 0x160, 0x15c
  join_drop_slot16 344, 368, 1, 0x178, 0x174
  intro rb15 hcs15; rw [← callee_saved_regs_eq hcs15]
  refine unpack_dropSlotReady5 fun cap15 bufPtr15 lenWord15 _h24 hcap15 hreq15 hne15 => ?_
  have hd0 : DropSliceReady m.Block 2 (basePtr + 368#64 + 24#64) 0 = emp := rfl
  rw [hd0, emp_sepConj]; dsimp only [stackSlots]; sym_steps; sym_branch hcbz15
  · rcases (cap_ofNat64_eq_zero_iff hcap15).mp hcbz15 with rfl; simp only [↓reduceIte, emp_sepConj]; sym_steps
    refine bupd_rest (stackSlots ∗ ptsToUninit basePtr 392 ∗ (tailFixed ∗ m.Heap physAvail slotsAvail))
      (by dsimp only [stackSlots]
          sep_rw [merge_slot_uninit basePtr (basePtr + 368#64) 0#64 bufPtr15 lenWord15 368 392 rfl rfl (by omega)]
          sep_frame) ?_
    dsimp only [stackSlots, tailFixed, postGoal]; rw [hsplit]; sym_stack_free; sym_ret
  · have hc15 : cap15 ≠ 0 := by rintro rfl; simp at hcbz15
    simp only [hc15, ↓reduceIte]
    have _hven15 := hpl.no_veneers dropPolyEncoderAtom.id 0x194
    sym_steps to 0x194
    have _hlsl15 : _ = cap15 * 2 := lsl1_cap_toNat hreq15
    refine bupd_rest
      (stackSlots ∗ ptsToUninit bufPtr15 (cap15 * 2) ∗ m.Block bufPtr15 (cap15 * 2) ∗
        ptsToUninit basePtr 392 ∗ (tailFixed ∗ m.Heap physAvail slotsAvail))
      (by dsimp only [stackSlots]
          sep_rw [merge_slot_uninit basePtr (basePtr + 368#64) (BitVec.ofNat 64 cap15) bufPtr15
            lenWord15 368 392 rfl rfl (by omega)]
          sep_frame) ?_
    dsimp only [stackSlots, tailFixed, postGoal]; rw [hsplit]; sym_stack_free
    sym_call (dealloc_no_refund_ok m bufPtr15 (cap15 * 2) physAvail slotsAvail deallocSN hdealloc); sep_frame

set_option maxHeartbeats 300000 in
/-- Fixed-budget `AbiCallOk` contract for `drop_glue<PolyEncoder>` (`0x190 = 400` B). -/
theorem drop_poly_encoder_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropPolyEncoderAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x190
        (PolyEncoderOwn m.Block ptr .full enc) physAvail slotsAvail (32 + deallocSN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropPolyEncoderAtom pl :=
    Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [dropGlueFixedSpec]
  refine reaches_pull_pure_4 fun hx0 => ?_; subst hx0; set basePtr := rb.x0
  refine Reaches.bupd_left
    (Q := (∃ₛ w0 : BitVec 64, ∃ₛ bss : List (List (BitVec 8)),
        ⌜basePtr.toNat + 0x190 ≤ 2 ^ 64 ∧ bss.length = 16⌝ ∗
        ptsToU64 basePtr .full w0 ∗ FlatVecSliceOwn m.Block 2 2 (basePtr + 8#64) bss ∗
        ptsToUninit (basePtr + 0x188#64) 8) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + deallocSN) ∗ m.Heap physAvail slotsAvail))
    (by sep_rw [polyEncoderOwn_unpack_hdr8 m.Block basePtr enc]; sep_frame) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun w0 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bss => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hbnd400, hlen16⟩ => ?_
  set postGoal : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp (32 + deallocSN) ∗
      (ptsToUninit basePtr 0x190 ∗ m.Heap physAvail slotsAvail)
  refine Reaches.bupd_left
    (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + deallocSN) ∗
      ptsToU64 basePtr .full w0 ∗ DropSliceReady m.Block 2 (basePtr + 8#64) 16 ∗
      (ptsToUninit (basePtr + 0x188#64) 8 ∗ m.Heap physAvail slotsAvail))
    (by rw [← hlen16]; sep_rw [flatVecSliceOwn_to_dropSliceReady m (basePtr + 8#64) bss]; sep_frame) ?_
  sym_stack_alloc 32; sym_steps to 0x0c; rw [Nat.add_sub_cancel_left]
  let rb_frame : MachineRegs := { rb with x19 := basePtr, x29 := rb.sp - 32#64, sp := rb.sp - 32#64 }
  let stackSlots : SepProp :=
    ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x19) ∗
    ptsToUninit (rb.sp - 32#64 + 16#64 + 8#64) 8 ∗ StackBelow (rb.sp - 32#64) deallocSN
  let tailFixed : SepProp := ptsToUninit (basePtr + 0x188#64) 8
  refine fold_stackSlots4 ?_
  change Reaches onExit _ (ctx ∗ regsOwn _ ∗ stackSlots ∗ ptsToU64 basePtr .full w0 ∗
    DropSliceReady m.Block 2 (basePtr + 8#64) 16 ∗ (tailFixed ∗ m.Heap physAvail slotsAvail)) postGoal
  suffices hslot1 : ∀ rb_next : MachineRegs, CalleeSavedPreserved rb_frame rb_next →
      Reaches onExit (pl.atomAddr dropPolyEncoderAtom.id + BitVec.ofNat 64 0x28)
        (ctx ∗ regsOwn rb_next ∗ stackSlots ∗ ptsToUninit basePtr 32 ∗
          DropSliceReady m.Block 2 (basePtr + BitVec.ofNat 64 32) 15 ∗
          (tailFixed ∗ m.Heap physAvail slotsAvail)) postGoal by
    refine unpack_dropSlotReady5 fun cap bufPtr lenWord _h24 hcap63 hreq63 hne => ?_
    have ha16 : (basePtr + 8#64) + 8#64 = basePtr + 16#64 := by rw [BitVec.add_assoc]; rfl
    have ha24 : (basePtr + 8#64) + 16#64 = basePtr + 24#64 := by rw [BitVec.add_assoc]; rfl
    have ha32 : (basePtr + 8#64) + 24#64 = basePtr + BitVec.ofNat 64 32 := by rw [BitVec.add_assoc]; rfl
    rw [ha16, ha24, ha32]; sym_steps; sym_branch hcbz
    · simp only [readSlice_leBytes64_pair, word64OfBytesLE_leBytes64_pair_8] at hcbz
      rcases (cap_ofNat64_eq_zero_iff hcap63).mp hcbz with rfl; simp only [↓reduceIte, emp_sepConj]
      refine join_slot_bupd (by prove_cs) hslot1 ?_
      rw [← ha16, ← ha24]; sep_rw [ptsTo_uninit_of_full basePtr (leBytes64 w0)]
      sep_rw [merge_slot_uninit basePtr (basePtr + BitVec.ofNat 64 8) 0#64 bufPtr lenWord 8 32 rfl rfl (by omega)]
      sep_frame
    · simp only [readSlice_leBytes64_pair, word64OfBytesLE_leBytes64_pair_8] at hcbz
      have hcap0 : cap ≠ 0 := by rintro rfl; simp at hcbz
      simp only [hcap0, ↓reduceIte]
      have _hven := hpl.no_veneers dropPolyEncoderAtom.id 0x24
      dsimp only [stackSlots]; sym_steps
      have _hlsl : _ = cap * 2 := lsl1_cap_toNat hreq63
      sym_call (dealloc_no_refund_ok m bufPtr (cap * 2) physAvail slotsAvail deallocSN hdealloc)
      refine join_slot_bupd (by prove_cs) hslot1 ?_
      dsimp only [stackSlots]; rw [← ha16, ← ha24]
      sep_rw [ptsTo_uninit_of_full basePtr (leBytes64 w0)]
      sep_rw [merge_slot_uninit basePtr (basePtr + BitVec.ofNat 64 8) (BitVec.ofNat 64 cap)
        bufPtr lenWord 8 32 rfl rfl (by omega)]; sep_frame
  join_drop_slot16 32, 56, 14, 0x40, 0x3c
  join_drop_slot16 56, 80, 13, 0x58, 0x54
  join_drop_slot16 80, 104, 12, 0x70, 0x6c
  join_drop_slot16 104, 128, 11, 0x88, 0x84
  join_drop_slot16 128, 152, 10, 0xa0, 0x9c
  join_drop_slot16 152, 176, 9, 0xb8, 0xb4
  join_drop_slot16 176, 200, 8, 0xd0, 0xcc
  exact drop_poly_encoder_tail8 m rb basePtr physAvail slotsAvail deallocSN hbnd400 hsp hsp_bound hpl hcode hdealloc

/-- Fixed-budget `AbiCallOk` contract for `drop_glue<PolyEncoder>` on `PolyEncoderTag64Own`. -/
theorem drop_poly_encoder_tag64_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (enc : PolyEncoder) (physAvail slotsAvail deallocSN : Nat)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    AbiCallOk onExit (pl.atomAddr dropPolyEncoderAtom.id) ctx
      (dropGlueFixedSpec m.Heap ptr 0x190
        (PolyEncoderTag64Own m.Block ptr .full enc) physAvail slotsAvail (32 + deallocSN)) :=
  AbiCallOk.conseq
    (spec := dropGlueFixedSpec m.Heap ptr 0x190
      (PolyEncoderOwn m.Block ptr .full enc) physAvail slotsAvail (32 + deallocSN))
    (Nat.le_refl _)
    (fun _ => sepConj_mono_right _
      (sepConj_mono_left _ (polyEncoderTag64Own_entails_polyEncoderOwn m.Block ptr .full enc)))
    (fun _ _ => Entails.rfl)
    (drop_poly_encoder_fixed_ok m ptr enc physAvail slotsAvail deallocSN hpl hctx hdealloc)

end LibsignalBinary.Proofs.Cli.SpqrSendDropPoly
