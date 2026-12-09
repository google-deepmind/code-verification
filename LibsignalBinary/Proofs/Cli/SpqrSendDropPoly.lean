/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib
public import ProofLib.ABI.V2
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import ProofLib.IPM
import ProofLib.VDec.V2
import GeneratedLean.VDec.CliSpqrDropPolyEncDecomp
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.PolyDropBase
import LibsignalBinary.Proofs.Spqr.PolyDrop16
import LibsignalBinary.Proofs.Spqr.ProtoDropBase

/-!
# `libsignal_cli_ratchet` `PolyDecoder` & `PolyEncoder` Drop Glues (`Cli.SpqrSendDropPoly`)

Proves `0-sorry` `AbiCallOk` contracts in [LibsignalBinary](../../../README.md) for:
1. `dropPolyDecoderAtom` (`105i`: `drop_in_place<PolyDecoder>`), clone-transferred from `Spqr.PolyDrop16`,
2. `dropPolyEncoderAtom` (`105i`: `drop_in_place<PolyEncoder>` on `PolyEncoderOwn` & `PolyEncoderTag64Own`) via `ProofLib.VDec.V2` + `IPM`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendDropPoly

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  regsOwn StackBelow Reaches sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left sepExists_mono ptsTo_append ptsToUninit_add bupd_intro
)
open AtomSep.ObjLink (
  LinkPlacement CodeAtomLoaded rebindPlSym rebindPlSym_atomAddr_self codeAtomLoaded_rebindSym
)
open AtomSep.ABI.V2 (CallSpec CallSig)
open AtomSep.IPM (ptsToU64_to_uninit ptsToUninit_merge)
open VDec.Lift (FrameLayout)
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
  DeallocOk freeBlockNoRefundCallSpec dealloc_no_refund_fnSpecAt
  dropGlueFixedSpec dropGlueCallSpec atomVeneers_of_placement
  FlatVecSliceOwn polySliceOwn_eq_flatVecSliceOwn pointSliceOwn_eq_flatVecSliceOwn
  DropSlotReady DropSliceReady flatVecSliceOwn_to_dropSliceReady
  ipm_cut_step dropSlotReady_open dropSliceReady_cons dropSliceReady_cons_at
  vecHdr24_to_uninit vecHdr24_to_uninit_off pair_u32_pad4_to_uninit8 cap_ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Spqr.PolyBase (dropGlueSortedSet16Atom)
open LibsignalBinary.Proofs.Spqr.PolyDrop16 (drop_glue_sorted_set16_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDropBase (decoder_tail16_to_uninit)
open GeneratedLean.VDec.CliSpqrDropPolyEncDecomp (
  cliSpqrDropPolyEncMachCFG cliSpqrDropPolyEncHints
  cliSpqrDropPolyEncIR cliSpqrDropPolyEnc_decompiled
)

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
    refine Entails.trans ?_ (bupd_intro _)
    dsimp only [m']
    refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + deallocSN) ∗
        ((SortedSetSliceOwn m.Block rb.x0 .full dec.pts ∗ m.Heap physAvail slotsAvail) ∗
          ptsToUninit (rb.x0 + 0x180#64) 16)) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, by omega, hlen⟩ Entails.rfl))))
  · refine Reaches.mono_post (fun pc' => ?_) (hframe rb (32 + deallocSN) hsp (Nat.le_refl _))
    apply sepConj_mono_right; apply sepExists_mono; intro rb'
    apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
    dsimp only [AtomSep.AbiSpec.frame, m']; rw [hsplit]; sep_perm

/-! ## 2. `drop_in_place<PolyEncoder>` (`dropPolyEncoderAtom`, `105i`) via `ProofLib.VDec.V2` -/

private theorem bv_cap_mul2 {cap : Nat} (h : cap * 2 < 2 ^ 63) :
    BitVec.ofNat 64 cap <<< 1 = BitVec.ofNat 64 (cap * 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64), Nat.mod_eq_of_lt (by omega : cap * 2 < 2 ^ 64),
    show (2 : Nat) ^ 1 = 2 by decide]

private theorem polyEncoderOwn_unpack_hdr8 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) :
    PolyEncoderOwn block ptr .full enc ⊢
      |==> ∃ₛ w0 : BitVec 64, ∃ₛ bss : List (List (BitVec 8)),
        ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ bss.length = 16⌝ ∗
        ptsToU64 ptr .full w0 ∗ FlatVecSliceOwn block 2 2 (ptr + 8#64) bss ∗
        ptsToUninit (ptr + 0x188#64) 8 := by
  iStart as h
  dsimp only [PolyEncoderOwn]
  iDestruct h as ⟨%pad0, %pad1, [%hp [hpad0 [hidx [hpad1 hbody]]]]⟩
  rcases hp with ⟨hbnd, hp0, hp1⟩
  obtain ⟨b4, b5, b6, b7, rfl⟩ : ∃ b4 b5 b6 b7, pad0 = [b4, b5, b6, b7] := by
    rcases pad0 with _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩ <;> simp at hp0
    exact ⟨b4, b5, b6, b7, rfl⟩
  have hhi := pair_u32_pad4_to_uninit8 (ptr + 0x188#64) enc.idx pad1 hp1
  rw [show (ptr + 0x188#64) + 4#64 = ptr + 0x18c#64 by bv_omega] at hhi
  iMod (hhi) with [hidx hpad1] as huHi
  have hmk64 : ∀ tag : BitVec 32, ∃ w0 : BitVec 64,
      (ptsToU32 ptr .full tag ∗ ptsTo (ptr + 4#64) .full [b4, b5, b6, b7]) = ptsToU64 ptr .full w0 := by
    intro tag
    let w0 : BitVec 64 := BitVec.setWidth 64 tag ||| (BitVec.setWidth 64 b4 <<< 32) |||
      (BitVec.setWidth 64 b5 <<< 40) ||| (BitVec.setWidth 64 b6 <<< 48) ||| (BitVec.setWidth 64 b7 <<< 56)
    refine ⟨w0, ?_⟩
    have hbytes : leBytes32 tag ++ [b4, b5, b6, b7] = leBytes64 w0 := by
      dsimp only [leBytes32, leBytes64, w0]; simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (apply BitVec.eq_of_getLsbD_eq; intro i hi; interval_cases i <;> simp)
    have happ := ptsTo_append (addr := ptr) (dq := .full) (bs1 := leBytes32 tag) (bs2 := [b4, b5, b6, b7]) (by dsimp [leBytes32]; decide)
    change (ptsTo ptr .full (leBytes32 tag) ∗ ptsTo (ptr + 4#64) .full [b4, b5, b6, b7]) = ptsTo ptr .full (leBytes64 w0)
    change ptsTo ptr .full (leBytes32 tag ++ [b4, b5, b6, b7]) = (ptsTo ptr .full (leBytes32 tag) ∗ ptsTo (ptr + 4#64) .full [b4, b5, b6, b7]) at happ
    rw [← happ, hbytes]
  cases enc.s with
  | points pts =>
    dsimp only
    iDestruct hbody as [%hlen [htag hpts]]
    obtain ⟨w0, hw0⟩ := hmk64 0#32
    iDestruct (Entails.of_eq hw0) with [htag hpad0] as hw
    rw [pointSliceOwn_eq_flatVecSliceOwn]
    iModIntro; iExists w0, (pts.map fun p : Point => gf16ListLeBytes p.value)
    iFrame!
  | polys polys =>
    dsimp only
    iDestruct hbody as [%hlen [htag hpolys]]
    obtain ⟨w0, hw0⟩ := hmk64 1#32
    iDestruct (Entails.of_eq hw0) with [htag hpad0] as hw
    rw [polySliceOwn_eq_flatVecSliceOwn]
    iModIntro; iExists w0, (polys.map fun p : Poly => gf16ListLeBytes p.coefficients)
    iFrame!

-- Linear step for one 2-byte-elem slot of `PolyEncoder` (`off` = 32, 56, ..., 344).
set_option hygiene false in
local macro "wp_drop_poly_slot" off:num "," nextOff:num "," rem:num "," nextBid:num : tactic =>
  `(tactic| (
    iDestruct (dropSliceReady_cons_at (ptr + BitVec.ofNat 64 $off) (ptr + BitVec.ofNat 64 $nextOff) $rem)
      with [hslice] as [hslot hslice]
    iApply (ipm_cut_step ((ptsToUninit (ptr + BitVec.ofNat 64 $off) 24 ∗ m.Heap physAvail slotsAvail) -∗
      VDec.V2.wpBlock onExit
        (VDec.V2.CallCfg.ofFn pl cliSpqrDropPolyEncMachCFG cliSpqrDropPolyEncHints deallocSN)
        cliSpqrDropPolyEncIR ab post $nextBid [.i64 ptr] tailPost) _)
    iSplitL [hslot hheap]
    · iIntros hk_slot
      iDestruct (dropSlotReady_open m.Block 2 (ptr + BitVec.ofNat 64 $off)) with [hslot] as
        ⟨%cap_s, %buf_s, %len_s, [%hp_s [hcap [hbuf [hlen htail]]]]⟩
      rcases hp_s with ⟨_h24, hcap63, hr63, hne_s⟩
      dsimp only [ptsToU64]
      wp_steps; wp_branch hcbz
      · rcases (cap_ofNat64_eq_zero_iff hcap63).mp hcbz with rfl
        iMod (vecHdr24_to_uninit_off ptr $off 0#64 buf_s len_s) with [hcap hbuf hlen] as hu_s
        iClear htail; iApply hk_slot; iFrame!
      · have hc_ne : cap_s ≠ 0 := by rintro rfl; simp at hcbz
        simp only [hc_ne, ↓reduceIte]
        iDestruct htail as [hbu hblk]
        wp_steps; try (simp only [Nat.reduceAdd]; wp_steps)
        rw [bv_cap_mul2 hr63]
        iDestruct (dealloc_no_refund_fnSpecAt m buf_s (cap_s * 2) physAvail slotsAvail deallocSN hdealloc) with [#hctx] as #hfree
        wp_call (freeBlockNoRefundCallSpec m.Heap m.Block buf_s (cap_s * 2) physAvail slotsAvail deallocSN)
        dsimp only [freeBlockNoRefundCallSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD,
          AtomSep.ABI.V2.AbiVal.as64]
        iSplitL [hbu hblk hheap]
        · iFrame!
        · iIntros hheap; iClear hfree
          iMod (vecHdr24_to_uninit_off ptr $off (BitVec.ofNat 64 cap_s) buf_s len_s)
            with [hcap hbuf hlen] as hu_s
          wp_steps; wp_jump; iApply hk_slot; iFrame!
    iIntros [hu_cur hheap]
    iDestruct (ptsToUninit_merge (addr := ptr) (m := $off) (n := 24)) with [hu_acc hu_cur] as hu_acc))

/-- Slots 1..7 (`blk 2 -> blk 16`, offsets `32..199`). -/
private theorem drop_poly_enc_mid7 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (physAvail slotsAvail deallocSN : Nat) (hdealloc : DeallocOk pl ctx m deallocSN)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List VDec.IR.Val → SepProp) :
    (ctx ∗ ptsToUninit ptr 32 ∗ DropSliceReady m.Block 2 (ptr + BitVec.ofNat 64 32) 15 ∗
      m.Heap physAvail slotsAvail ∗
      ((ptsToUninit ptr 200 ∗ DropSliceReady m.Block 2 (ptr + BitVec.ofNat 64 200) 8 ∗
        m.Heap physAvail slotsAvail) -∗
        VDec.V2.wpBlock onExit
          (VDec.V2.CallCfg.ofFn pl cliSpqrDropPolyEncMachCFG cliSpqrDropPolyEncHints deallocSN)
          cliSpqrDropPolyEncIR ab post 16 [.i64 ptr] tailPost)) ⊢
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropPolyEncMachCFG cliSpqrDropPolyEncHints deallocSN)
      cliSpqrDropPolyEncIR ab post 2 [.i64 ptr] tailPost := by
  iStart as [#hctx [hu_acc [hslice [hheap hk]]]]
  wp_drop_poly_slot 32, 56, 14, 4
  wp_drop_poly_slot 56, 80, 13, 6
  wp_drop_poly_slot 80, 104, 12, 8
  wp_drop_poly_slot 104, 128, 11, 10
  wp_drop_poly_slot 128, 152, 10, 12
  wp_drop_poly_slot 152, 176, 9, 14
  wp_drop_poly_slot 176, 200, 8, 16
  iApply hk; iFrame!

/-- Slots 8..14 (`blk 16 -> blk 30`, offsets `200..367`). -/
private theorem drop_poly_enc_hi7 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (physAvail slotsAvail deallocSN : Nat) (hdealloc : DeallocOk pl ctx m deallocSN)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List VDec.IR.Val → SepProp) :
    (ctx ∗ ptsToUninit ptr 200 ∗ DropSliceReady m.Block 2 (ptr + BitVec.ofNat 64 200) 8 ∗
      m.Heap physAvail slotsAvail ∗
      ((ptsToUninit ptr 368 ∗ DropSliceReady m.Block 2 (ptr + BitVec.ofNat 64 368) 1 ∗
        m.Heap physAvail slotsAvail) -∗
        VDec.V2.wpBlock onExit
          (VDec.V2.CallCfg.ofFn pl cliSpqrDropPolyEncMachCFG cliSpqrDropPolyEncHints deallocSN)
          cliSpqrDropPolyEncIR ab post 30 [.i64 ptr] tailPost)) ⊢
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropPolyEncMachCFG cliSpqrDropPolyEncHints deallocSN)
      cliSpqrDropPolyEncIR ab post 16 [.i64 ptr] tailPost := by
  iStart as [#hctx [hu_acc [hslice [hheap hk]]]]
  wp_drop_poly_slot 200, 224, 7, 18
  wp_drop_poly_slot 224, 248, 6, 20
  wp_drop_poly_slot 248, 272, 5, 22
  wp_drop_poly_slot 272, 296, 4, 24
  wp_drop_poly_slot 296, 320, 3, 26
  wp_drop_poly_slot 320, 344, 2, 28
  wp_drop_poly_slot 344, 368, 1, 30
  iApply hk; iFrame!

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
  refine VDec.V2.liftFn_abiCallOk_decompiled_withMaxCalleeStack
    dropPolyEncoderAtom cliSpqrDropPolyEncMachCFG cliSpqrDropPolyEncHints
    cliSpqrDropPolyEncIR
    (dropGlueCallSpec m.Heap ptr 0x190 (PolyEncoderOwn m.Block ptr .full enc) physAvail slotsAvail (32 + deallocSN))
    deallocSN hcode (atomVeneers_of_placement dropPolyEncoderAtom hpl)
    cliSpqrDropPolyEnc_decompiled ?_
    (hstack := by dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSig.c, cliSpqrDropPolyEncHints])
    (hchkShape := by dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSig.c]; decide)
  v2_start as [#hctx hpre]
  dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iDestruct hpre as [%hx0 [hown hheap]]
  subst a0
  iMod (polyEncoderOwn_unpack_hdr8 m.Block ptr enc) with [hown] as ⟨%w0, %bss, [%hp [hw0 [hflat huHi]]]⟩
  rcases hp with ⟨_hbnd400, hlen16⟩
  iMod (flatVecSliceOwn_to_dropSliceReady m (ptr + 8#64) bss) with [hflat] as hslice
  rw [hlen16]
  -- Slot 0 (`blk 0`: `loadPair64` reads `w0` at `ptr` and `cap0` at `ptr + 8`, joins at `blk 2`)
  iDestruct (dropSliceReady_cons_at (ptr + 8#64) (ptr + BitVec.ofNat 64 32) 15) with [hslice] as [hslot0 hslice]
  iApply (ipm_cut_step ((ptsToUninit ptr 32 ∗ m.Heap physAvail slotsAvail) -∗
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropPolyEncMachCFG cliSpqrDropPolyEncHints deallocSN)
      cliSpqrDropPolyEncIR allocaBase (fun _ => (ptsToUninit ptr 400 ∗ m.Heap physAvail slotsAvail) ∗ emp)
      2 [.i64 ptr] (fun _ => ptsToUninit ptr 400 ∗ m.Heap physAvail slotsAvail)) _)
  iSplitL [hw0 hslot0 hheap]
  · iIntros hk0
    iDestruct (dropSlotReady_open m.Block 2 (ptr + 8#64)) with [hslot0] as
      ⟨%cap0, %buf0, %len0, [%hp0 [hcap [hbuf [hlen htail]]]]⟩
    rcases hp0 with ⟨_h24, hcap0, hr0, hne0⟩
    dsimp only [ptsToU64]
    wp_steps; wp_branch hcbz0
    · rcases (cap_ofNat64_eq_zero_iff hcap0).mp hcbz0 with rfl
      iMod (ptsToU64_to_uninit ptr w0) with [hw0] as huW
      iMod (vecHdr24_to_uninit_off ptr 8 0#64 buf0 len0) with [hcap hbuf hlen] as huS
      iDestruct (ptsToUninit_merge (addr := ptr) (m := 8) (n := 24)) with [huW huS] as hu32
      iClear htail; iApply hk0; iFrame!
    · have hc0 : cap0 ≠ 0 := by rintro rfl; simp at hcbz0
      simp only [hc0, ↓reduceIte]
      iDestruct htail as [hbu hblk]
      wp_steps; rw [bv_cap_mul2 hr0]
      iDestruct (dealloc_no_refund_fnSpecAt m buf0 (cap0 * 2) physAvail slotsAvail deallocSN hdealloc) with [#hctx] as #hfree
      wp_call (freeBlockNoRefundCallSpec m.Heap m.Block buf0 (cap0 * 2) physAvail slotsAvail deallocSN)
      dsimp only [freeBlockNoRefundCallSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD,
        AtomSep.ABI.V2.AbiVal.as64]
      iSplitL [hbu hblk hheap]
      · iFrame!
      · iIntros hheap; iClear hfree
        iMod (ptsToU64_to_uninit ptr w0) with [hw0] as huW
        iMod (vecHdr24_to_uninit_off ptr 8 (BitVec.ofNat 64 cap0) buf0 len0) with [hcap hbuf hlen] as huS
        iDestruct (ptsToUninit_merge (addr := ptr) (m := 8) (n := 24)) with [huW huS] as hu32
        wp_steps; wp_jump; iApply hk0; iFrame!
  iIntros [hu32 hheap]
  -- Slots 1..7 (`blk 2 -> blk 16`)
  iApply (drop_poly_enc_mid7 m ptr physAvail slotsAvail deallocSN hdealloc allocaBase _ _)
  iFrame!
  iIntros [hu200 [hslice hheap]]
  -- Slots 8..14 (`blk 16 -> blk 30`)
  iApply (drop_poly_enc_hi7 m ptr physAvail slotsAvail deallocSN hdealloc allocaBase _ _)
  iFrame!
  iIntros [hu368 [hslice hheap]]
  -- Slot 15 (`ptr + 368`, tail call or return)
  iDestruct (dropSliceReady_cons m.Block 2 (ptr + BitVec.ofNat 64 368) 0) with [hslice] as [hslot15 hnil]
  iClear hnil
  iDestruct (dropSlotReady_open m.Block 2 (ptr + BitVec.ofNat 64 368)) with [hslot15] as
    ⟨%cap15, %buf15, %len15, [%hp15 [hcap [hbuf [hlen htail]]]]⟩
  rcases hp15 with ⟨_h24, hcap15, hr15, hne15⟩
  dsimp only [ptsToU64]
  wp_steps; wp_branch hcbz15
  · rcases (cap_ofNat64_eq_zero_iff hcap15).mp hcbz15 with rfl
    iMod (vecHdr24_to_uninit_off ptr 368 0#64 buf15 len15) with [hcap hbuf hlen] as hu15
    iClear htail
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 368) (n := 24)) with [hu368 hu15] as hu392
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 392) (n := 8)) with [hu392 huHi] as hu400
    wp_steps; wp_ret
  · have hc15 : cap15 ≠ 0 := by rintro rfl; simp at hcbz15
    simp only [hc15, ↓reduceIte]
    iDestruct htail as [hbu hblk]
    wp_steps; rw [bv_cap_mul2 hr15]
    iMod (vecHdr24_to_uninit_off ptr 368 (BitVec.ofNat 64 cap15) buf15 len15) with [hcap hbuf hlen] as hu15
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 368) (n := 24)) with [hu368 hu15] as hu392
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 392) (n := 8)) with [hu392 huHi] as hu400
    iDestruct (dealloc_no_refund_fnSpecAt m buf15 (cap15 * 2) physAvail slotsAvail deallocSN hdealloc) with [#hctx] as #hfree
    wp_tail_call (freeBlockNoRefundCallSpec m.Heap m.Block buf15 (cap15 * 2) physAvail slotsAvail deallocSN)
    · dsimp only [freeBlockNoRefundCallSpec, CallSpec.fn3_void, CallSig.c, cliSpqrDropPolyEncHints]; omega
    · dsimp only [freeBlockNoRefundCallSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD,
        AtomSep.ABI.V2.AbiVal.as64, cliSpqrDropPolyEncIR]
      iSplitL [hbu hblk hheap]
      · iFrame!
      · iSplitL []
        · iFrame!
        · iIntros %_rv hheap; iModIntro; iFrame!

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
