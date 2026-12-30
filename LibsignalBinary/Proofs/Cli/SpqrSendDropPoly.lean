/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5SpqrDropPolyEncDecomp
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.PolyDropBase
import LibsignalBinary.Proofs.Spqr.PolyDrop16
import LibsignalBinary.Proofs.Spqr.ProtoDropBase
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `libsignal_cli_ratchet` `PolyDecoder` & `PolyEncoder` Drop Glues (`Cli.SpqrSendDropPoly`)

Verifies `drop_poly_decoder_fixed_ok` (clone-transferred from `Spqr.PolyDrop16`),
`drop_poly_encoder_fixed_ok`, and `drop_poly_encoder_tag64_fixed_ok` via ProofLib V5
(`MidProg`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendDropPoly

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepConj_mono_left sepConj_mono_right ptsTo_append
)
open AtomSep.ObjLink (
  LinkPlacement CodeAtomLoaded rebindPlSym rebindPlSym_atomAddr_self codeAtomLoaded_rebindSym
)
open AtomSep.IPM (ptsToU64_to_uninit ptsToUninit_merge)
open ProofLib.V4 (Val V4CallSpec V4Block wpBlockTerm)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout aapcs64CallConv arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec callConvToCallSig?_aapcs64C)
open ProofLib.Core.V5 (MidProg progArch wpProgCall_enter)
open ProofLib.Arm64.V5 (
  Arm64ExtSound arm64ProgLinked_empty arm64ProgLinked_add abiCallOk_of_wpProgCall_gpr
  abiCallOk_bupd_pre fnSpecAt_of_abiCallOk_gpr wpProgOps_call_ext_gpr0
  wpProgTerm_tailCall_ext_gpr0 aapcs64GprVals
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (Point Poly SortedSetPt PolyEncoder PolyDecoder)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  dropPolyDecoderAtom dropPolyEncoderAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  gf16ListLeBytes SortedSetSliceOwn PolyEncoderOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  PolyEncoderTag64Own polyEncoderTag64Own_entails_polyEncoderOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  DeallocOk freeBlockNoRefundSpec dealloc_no_refund_ok
  dropGlueFixedSpec atomVeneers_of_placement
  FlatVecSliceOwn polySliceOwn_eq_flatVecSliceOwn pointSliceOwn_eq_flatVecSliceOwn
  DropSlotReady DropSliceReady flatVecSliceOwn_to_dropSliceReady
  ipm_cut_step dropSlotReady_open dropSliceReady_cons dropSliceReady_cons_at
  vecHdr24_to_uninit pair_u32_pad4_to_uninit8 cap_ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Spqr.PolyBase (dropGlueSortedSet16Atom)
open LibsignalBinary.Proofs.Spqr.PolyDrop16 (drop_glue_sorted_set16_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDropBase (decoder_tail16_to_uninit)
open GeneratedLean.VDec.CliV5SpqrDropPolyEncDecomp (
  cliSpqrDropPolyEnc_ccTable cliSpqrDropPolyEnc_hints
  cliSpqrDropPolyEnc_l2 cliSpqrDropPolyEnc_lowerSoundWith
)

/-! ## 1. `drop_in_place<PolyDecoder>` (`dropPolyDecoderAtom`, Clone Transfer) -/

private theorem drop_poly_decoder_bytes_eq :
    dropPolyDecoderAtom.bytes = dropGlueSortedSet16Atom.bytes := by decide +kernel

private theorem sortedSetSliceOwn_eq_spqr (block : BitVec 64 → Nat → SepProp) :
    ∀ (basePtr : BitVec 64) (sets : List SortedSetPt),
      SortedSetSliceOwn block basePtr .full sets =
        LibsignalBinary.Proofs.Spqr.Defs.SortedSetSliceOwn block basePtr .full sets
  | _, [] => rfl
  | p, _ :: rest => congrArg (_ ∗ ·) (sortedSetSliceOwn_eq_spqr block (p + 24#64) rest)

/-- Fixed-budget `AbiCallOk` contract for `drop_glue<PolyDecoder>` (`0x190 = 400` B). -/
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
    Entails.trans hcode
      (codeAtomLoaded_rebindSym (hbytes := drop_poly_decoder_bytes_eq) (hrelocs := by decide))
  have hpl' : LibsignalBinary.Proofs.Spqr.PolyDropBase.SpqrDropPlacement pl' := by
    refine ⟨fun off _ => ?_, ?_, fun off _ => ?_, fun off _ => ?_⟩ <;>
      dsimp only [pl', rebindPlSym] <;> split <;> exact hpl.no_veneers _ _
  let m' : MallocngIface onExit pl' := { m with }
  have hbase := drop_glue_sorted_set16_atom_ok (pl := pl') m' ptr dec.pts
    physAvail slotsAvail deallocSN hpl' hcode' hdealloc
  rw [rebindPlSym_atomAddr_self] at hbase
  have hbupd := abiCallOk_bupd_pre (AbiCallOk.frame (ptsToUninit (ptr + 0x180#64) 16) hbase)
  refine AbiCallOk.conseq ?_ (fun rb => ?_) (fun _ _ => ?_) hbupd
  · exact Nat.le_refl _
  · dsimp only [dropGlueFixedSpec, AtomSep.AbiSpec.frame, m']
    ipm enter as [pure hx0, hdec, hheap]
    subst hx0
    dsimp only [PolyDecoderOwn]
    ipm have exists pad, [pure hp, hsets, hneed, hcomp, hpadP] from hyp hdec
    rcases hp with ⟨hbnd, hlen, _, hpad⟩
    have htail := decoder_tail16_to_uninit (rb.x0 + 0x180#64)
      (BitVec.ofNat 64 dec.ptsNeeded) (if dec.isComplete then 1#8 else 0#8) pad hpad
    rw [show (rb.x0 + 0x180#64) + 8#64 = rb.x0 + 0x188#64 by bv_omega,
        show (rb.x0 + 0x180#64) + 9#64 = rb.x0 + 0x189#64 by bv_omega] at htail
    ipm update hu16 consuming [hneed, hcomp, hpadP] by htail
    rw [← sortedSetSliceOwn_eq_spqr]
    ipm update intro; ipm frame!
  · dsimp only [dropGlueFixedSpec, AtomSep.AbiSpec.frame, m']
    ipm enter as [[hu384, hheap], hu16]
    ipm have hu400 := combine [hu384, hu16]
    ipm frame!

/-! ## 2. `drop_in_place<PolyEncoder>` (`dropPolyEncoderAtom`) via ProofLib V5 (`MidProg`) -/

private def deallocV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    V4CallSpec SepProp :=
  mkV4GprSpec 1 3 0
    (fun xs =>
      ⌜xs.getD 0 0#64 = ptr ∧ ptr ≠ 0#64⌝ ∗
      ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap physAvail slotsAvail)
    (fun _ _ => m.Heap physAvail slotsAvail)

private def polyExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) : Arm64EnvCtx :=
  { symAddr := fun s => if s == 0 then pl.symAddr rustDeallocSym
      else pl.atomAddr dropPolyEncoderAtom.id
    calls := fun sym cc spec =>
      sym = 0 ∧ cc = 1 ∧ ∃ (ptr : BitVec 64) (req : Nat),
        spec = deallocV4Spec m ptr req physAvail slotsAvail
    callsInd := fun _ _ _ => False
    callConvs := cliSpqrDropPolyEnc_ccTable }

private theorem polyExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail deallocSN : Nat)
    (hdealloc : DeallocOk pl ctx m deallocSN) :
    Arm64ExtSound onExit ctx (polyExt m physAvail slotsAvail)
      (fun s => if s == 0 then deallocSN else 32 + deallocSN) .sysv := by
  intro sym ccId cc sig spec hcall hcc hsig
  rcases hcall with ⟨rfl, rfl, ptr, req, rfl⟩
  dsimp only [polyExt] at hcc ⊢
  have hcc1 : cliSpqrDropPolyEnc_ccTable.lookup 1 = some (aapcs64CallConv 3 0 0 0 false) := rfl
  rw [hcc1] at hcc; injection hcc with hcc; subst hcc
  simp only [BEq.rfl, ↓reduceIte] at hsig ⊢
  rw [callConvToCallSig?_aapcs64C 3 0 deallocSN .sysv (by decide) (by decide)] at hsig
  injection hsig with hsig; subst hsig
  exact fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 3) (nRets := 0) (stackNeed := deallocSN)
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [freeBlockNoRefundSpec, aapcs64GprVals, List.getD]
      ipm enter as [pure hp, hu, hb, hh]
      rcases hp with ⟨hx0, hne⟩
      ipm frame!; exact ⟨hx0, hne⟩)
    (fun _ _ => by dsimp only [freeBlockNoRefundSpec]; exact Entails.rfl)
    (dealloc_no_refund_ok m ptr req physAvail slotsAvail deallocSN hdealloc)
    (by decide) (by decide)

private theorem bupd_uninit_merge (addr : BitVec 64) (n1 n2 : Nat) :
    ((|==> ptsToUninit addr n1) ∗ (|==> ptsToUninit (addr + BitVec.ofNat 64 n1) n2)) ⊢
      |==> ptsToUninit addr (n1 + n2) := by
  ipm enter as [h1, h2]
  ipm update hu1 from hyp h1
  ipm update hu2 from hyp h2
  ipm have hall consuming [hu1, hu2] by ptsToUninit_merge (addr := addr) (m := n1) (n := n2)
  ipm update intro; ipm frame!

private theorem polyEncoderOwn_unpack_hdr8 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) :
    PolyEncoderOwn block ptr .full enc ⊢
      |==> ∃ₛ w0 : BitVec 64, ∃ₛ bss : List (List (BitVec 8)),
        ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ bss.length = 16⌝ ∗
        ptsToU64 ptr .full w0 ∗ FlatVecSliceOwn block 2 2 (ptr + 8#64) bss ∗
        ptsToUninit (ptr + 0x188#64) 8 := by
  ipm enter as h
  dsimp only [PolyEncoderOwn]
  ipm have exists pad0, exists pad1, [pure hp, hpad0, hidx, hpad1, hbody] from hyp h
  rcases hp with ⟨hbnd, hp0, hp1⟩
  obtain ⟨b4, b5, b6, b7, rfl⟩ : ∃ b4 b5 b6 b7, pad0 = [b4, b5, b6, b7] := by
    rcases pad0 with _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩ <;> simp at hp0
    exact ⟨b4, b5, b6, b7, rfl⟩
  have hhi := pair_u32_pad4_to_uninit8 (ptr + 0x188#64) enc.idx pad1 hp1
  rw [show (ptr + 0x188#64) + 4#64 = ptr + 0x18c#64 by bv_omega] at hhi
  ipm update huHi consuming [hidx, hpad1] by hhi
  have hmk64 : ∀ tag : BitVec 32, ∃ w0 : BitVec 64,
      (ptsToU32 ptr .full tag ∗ ptsTo (ptr + 4#64) .full [b4, b5, b6, b7]) =
        ptsToU64 ptr .full w0 := by
    intro tag
    let w0 : BitVec 64 := BitVec.setWidth 64 tag ||| (BitVec.setWidth 64 b4 <<< 32) |||
      (BitVec.setWidth 64 b5 <<< 40) ||| (BitVec.setWidth 64 b6 <<< 48) |||
      (BitVec.setWidth 64 b7 <<< 56)
    refine ⟨w0, ?_⟩
    have hbytes : leBytes32 tag ++ [b4, b5, b6, b7] = leBytes64 w0 := by
      dsimp only [leBytes32, leBytes64, w0]
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (apply BitVec.eq_of_getLsbD_eq; intro i hi; interval_cases i <;> simp)
    have happ := ptsTo_append (addr := ptr) (dq := .full)
      (bs1 := leBytes32 tag) (bs2 := [b4, b5, b6, b7]) (by dsimp [leBytes32]; decide)
    change (ptsTo ptr .full (leBytes32 tag) ∗ ptsTo (ptr + 4#64) .full [b4, b5, b6, b7]) =
      ptsTo ptr .full (leBytes64 w0)
    change ptsTo ptr .full (leBytes32 tag ++ [b4, b5, b6, b7]) =
      (ptsTo ptr .full (leBytes32 tag) ∗ ptsTo (ptr + 4#64) .full [b4, b5, b6, b7]) at happ
    rw [← happ, hbytes]
  cases enc.s with
  | points pts =>
    dsimp only
    ipm have [pure hlen, htag, hpts] from hyp hbody
    obtain ⟨w0, hw0⟩ := hmk64 0#32
    ipm have hw consuming [htag, hpad0] by Entails.of_eq hw0
    rw [pointSliceOwn_eq_flatVecSliceOwn]
    ipm update intro; ipm goal exists w0, (pts.map fun p : Point => gf16ListLeBytes p.value)
    ipm frame!
  | polys polys =>
    dsimp only
    ipm have [pure hlen, htag, hpolys] from hyp hbody
    obtain ⟨w0, hw0⟩ := hmk64 1#32
    ipm have hw consuming [htag, hpad0] by Entails.of_eq hw0
    rw [polySliceOwn_eq_flatVecSliceOwn]
    ipm update intro; ipm goal exists w0, (polys.map fun p : Poly => gf16ListLeBytes p.coefficients)
    ipm frame!

private def polyMidFn : ProofLib.Core.V5.MidFn :=
  { fn := cliSpqrDropPolyEnc_l2
    cc := 0
    abPred := FrameChunksAbLayout 32 cliSpqrDropPolyEnc_hints.chunks }

private def polyProg : MidProg :=
  MidProg.add MidProg.empty 1 polyMidFn

set_option hygiene false in
local macro "polyWP " bid:term:max : term =>
  `(wpBlockTerm
      (progArch arm64V4Arch .erased polyProg (polyExt m physAvail slotsAvail)
        { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased (polyExt m physAvail slotsAvail) { tlsBase := 0#64 }
      cliSpqrDropPolyEnc_l2 ab post post (fun o _ => onExit o) $bid [.int .w64 ptr])

private def polyCheckBlk (off callBlk nextBlk : Nat) : V4Block :=
  { params := [.int .w64]
    ops := [
      .pure (.const .w64 (BitVec.ofNat 64 off)) [],
      .pure (.bin .add .w64) [1, 0],
      .load .w64 0,
      .pure (.const .w64 0#64) [],
      .pure (.cmp .eq .w64) [1, 0]]
    term := .condBr 0 nextBlk [5] callBlk [5, 2] }

private def polyCallBlk (off nextBlk : Nat) : V4Block :=
  { params := [.int .w64, .int .w64]
    ops := [
      .pure (.const .w64 (BitVec.ofNat 64 (off + 8))) [],
      .pure (.bin .add .w64) [2, 0],
      .load .w64 0,
      .pure (.const .w64 1#64) [],
      .pure (.bin .shl .w64) [4, 0],
      .pure (.const .w32 2#32) [],
      .pure (.const .w64 2#64) [],
      .call 0 1 [4, 2, 0]]
    term := .br nextBlk [8] }

private theorem poly_mid14_blocks_ok :
    ∀ i : Fin 14,
      cliSpqrDropPolyEnc_l2.blocks[2 + 2 * i.val]? =
        some (polyCheckBlk (32 + 24 * i.val) (3 + 2 * i.val) (4 + 2 * i.val)) ∧
      cliSpqrDropPolyEnc_l2.blocks[3 + 2 * i.val]? =
        some (polyCallBlk (32 + 24 * i.val) (4 + 2 * i.val)) := by
  decide

private theorem poly_enter_blk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)
    {blkId : ProofLib.V4.BlockId} {blk : ProofLib.V4.V4Block} {args : List Val} {P : SepProp}
    (hBlk : cliSpqrDropPolyEnc_l2.blocks[blkId]? = some blk)
    (hBody : P ⊢ ProofLib.V4.wpOps (progArch arm64V4Arch .erased polyProg (polyExt m physAvail slotsAvail)
      { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (polyExt m physAvail slotsAvail) { tlsBase := 0#64 }
      ab (fun o _ => onExit o) blk.ops args.reverse fun env' =>
        ProofLib.V4.wpTerm (progArch arm64V4Arch .erased polyProg (polyExt m physAvail slotsAvail)
          { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (polyExt m physAvail slotsAvail) blkId
          (wpBlockTerm (progArch arm64V4Arch .erased polyProg (polyExt m physAvail slotsAvail)
            { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (polyExt m physAvail slotsAvail)
            { tlsBase := 0#64 } cliSpqrDropPolyEnc_l2 ab post post (fun o _ => onExit o))
          post post blk.term env') :
    P ⊢ wpBlockTerm (progArch arm64V4Arch .erased polyProg (polyExt m physAvail slotsAvail)
      { tlsBase := 0#64 } (fun o _ => onExit o)) .erased (polyExt m physAvail slotsAvail)
      { tlsBase := 0#64 } cliSpqrDropPolyEnc_l2 ab post post (fun o _ => onExit o) blkId args :=
  ProofLib.V4.Tactics.wpBlockTerm_enter_erased
    (A := progArch arm64V4Arch .erased polyProg (polyExt m physAvail slotsAvail)
      { tlsBase := 0#64 } (fun o _ => onExit o)) hBlk hBody

private theorem drop_poly_slot_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (physAvail slotsAvail : Nat)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp)
    (blkId callBlk nextBlk off : Nat)
    (hCheck : cliSpqrDropPolyEnc_l2.blocks[blkId]? = some (polyCheckBlk off callBlk nextBlk))
    (hCall : cliSpqrDropPolyEnc_l2.blocks[callBlk]? = some (polyCallBlk off nextBlk)) :
    (DropSlotReady m.Block 2 (ptr + BitVec.ofNat 64 off) ∗ m.Heap physAvail slotsAvail ∗
      (((|==> ptsToUninit (ptr + BitVec.ofNat 64 off) 24) ∗ m.Heap physAvail slotsAvail) -∗
        polyWP nextBlk)) ⊢ polyWP blkId := by
  ipm enter as [hslot, hheap, hk_slot]
  ipm have exists cap, exists buf, exists lenW, [pure hp, hcap, hbuf, hlen, htail]
    consuming hslot by dropSlotReady_open m.Block 2 (ptr + BitVec.ofNat 64 off)
  rcases hp with ⟨_, hcap63, _, hne⟩
  have hoff8 : ptr + BitVec.ofNat 64 (off + 8) = ptr + BitVec.ofNat 64 off + 8#64 := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  by_cases hcz : cap = 0
  · subst hcz
    ipm ctx clear [htail]
    v5_ipm_do
      refine poly_enter_blk m physAvail slotsAvail ab post hCheck ?_
      dsimp only [polyCheckBlk]
      prog_steps_block
    ipm have hbu consuming [hcap, hbuf, hlen] by
      vecHdr24_to_uninit (ptr + BitVec.ofNat 64 off) 0#64 buf lenW
    ipm goal apply hyp hk_slot; ipm frame!
  · have hnz : (BitVec.ofNat 64 cap == 0#64) = false :=
      Bool.eq_false_iff.mpr fun h => hcz ((cap_ofNat64_eq_zero_iff hcap63).mp h)
    have htail_eq :
        (if cap = 0 then emp else ptsToUninit buf (cap * 2) ∗ m.Block buf (cap * 2)) =
          (ptsToUninit buf (cap * 2) ∗ m.Block buf (cap * 2)) := by
      simp [hcz]
    ipm have [hubuf, hblk] consuming htail by Entails.of_eq htail_eq
    ipm have hbuf consuming hbuf by
      Entails.of_eq (congrArg (fun a => ptsToU64 a .full buf) hoff8.symm)
    v5_ipm_do
      refine poly_enter_blk m physAvail slotsAvail ab post hCheck ?_
      dsimp only [polyCheckBlk]
      prog_steps_block
      prog_branch_false by exact hnz
      refine poly_enter_blk m physAvail slotsAvail ab post hCall ?_
      dsimp only [polyCallBlk]
      prog_steps_block
    have hExtCall : (polyExt m physAvail slotsAvail).calls 0 1
        (deallocV4Spec m buf (cap * 2) physAvail slotsAvail) :=
      ⟨rfl, rfl, buf, cap * 2, rfl⟩
    ipm exit
    refine wpProgOps_call_ext_gpr0
      (xs := [buf, BitVec.ofNat 64 cap <<< 1, 2#64])
      (F := ptsToU64 (ptr + BitVec.ofNat 64 off) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + BitVec.ofNat 64 (off + 8)) .full buf ∗
        ptsToU64 (ptr + BitVec.ofNat 64 off + 16#64) .full lenW ∗
        (((|==> ptsToUninit (ptr + BitVec.ofNat 64 off) 24) ∗
          m.Heap physAvail slotsAvail) -∗ polyWP nextBlk))
      rfl hExtCall rfl rfl ?_ ?_
    · ipm enter; ipm ctx norm; ipm frame!
    · ipm enter as [hheap, hcap, hbuf, hlen, hk_slot]
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList]
      ipm have hbuf consuming hbuf by
        Entails.of_eq (congrArg (fun a => ptsToU64 a .full buf) hoff8)
      ipm have hbu consuming [hcap, hbuf, hlen] by
        vecHdr24_to_uninit (ptr + BitVec.ofNat 64 off) (BitVec.ofNat 64 cap) buf lenW
      ipm goal apply hyp hk_slot; ipm frame!

private theorem drop_poly_enc_mid14 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (physAvail slotsAvail : Nat)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (post : List Val → SepProp) :
    ∀ (k : Nat), k ≤ 14 →
      ((|==> ptsToUninit ptr (32 + 24 * (14 - k))) ∗
        DropSliceReady m.Block 2 (ptr + BitVec.ofNat 64 (32 + 24 * (14 - k))) (k + 1) ∗
        m.Heap physAvail slotsAvail ∗
        (((|==> ptsToUninit ptr 368) ∗ DropSliceReady m.Block 2 (ptr + BitVec.ofNat 64 368) 1 ∗
          m.Heap physAvail slotsAvail) -∗ polyWP 30)) ⊢ polyWP (2 + 2 * (14 - k))
  | 0, _ => by
    ipm enter as [hu, hsl, hh, hk]; ipm goal apply hyp hk; ipm frame!
  | k + 1, hk => by
    let i : Fin 14 := ⟨14 - (k + 1), by omega⟩
    have hi : 14 - (k + 1) = i.val := rfl
    have hnext : 14 - k = i.val + 1 := by omega
    ipm enter as [hu_acc, hslice, hheap, hk_end]
    have hcons := dropSliceReady_cons_at (block := m.Block) (elemSize := 2)
      (ptr + BitVec.ofNat 64 (32 + 24 * i.val))
      (ptr + BitVec.ofNat 64 (32 + 24 * (i.val + 1))) (k + 1)
      (by rw [show 32 + 24 * (i.val + 1) = (32 + 24 * i.val) + 24 by omega,
              BitVec.ofNat_add, BitVec.add_assoc])
    ipm have [hslot, hslice] consuming hslice by hcons
    have ⟨hChk, hCl⟩ := poly_mid14_blocks_ok i
    ipm goal apply by ipm_cut_step
      (((|==> ptsToUninit (ptr + BitVec.ofNat 64 (32 + 24 * i.val)) 24) ∗
        m.Heap physAvail slotsAvail) -∗ polyWP (4 + 2 * i.val)) _
    ipm goal split left [hslot, hheap]
    · ipm intro hk_slot
      ipm goal apply by drop_poly_slot_step m ptr physAvail slotsAvail ab post
        (2 + 2 * i.val) (3 + 2 * i.val) (4 + 2 * i.val) (32 + 24 * i.val) hChk hCl
      ipm frame!
    ipm intro [hu_cur, hheap]
    ipm have hu_acc consuming [hu_acc, hu_cur] by bupd_uninit_merge ptr (32 + 24 * i.val) 24
    have hstep := drop_poly_enc_mid14 m ptr physAvail slotsAvail ab post k (by omega)
    rw [hnext, show 2 + 2 * (i.val + 1) = 4 + 2 * i.val by omega,
        show 32 + 24 * (i.val + 1) = 32 + 24 * i.val + 24 by omega] at hstep
    ipm goal apply by hstep
    ipm frame!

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
  let ext := polyExt m physAvail slotsAvail
  let stackOf : ProofLib.V4.SymId → Nat := fun s => if s == 0 then deallocSN else 32 + deallocSN
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    polyExt_sound m physAvail slotsAvail deallocSN hdealloc
  have hLinked : ProofLib.Arm64.V5.Arm64ProgLinked onExit ctx polyProg ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rfl) fun envCtx _ _ _ hCalls => by
      refine cliSpqrDropPolyEnc_lowerSoundWith onExit pl ctx envCtx deallocSN
        (fun _ => deallocSN) hcode (atomVeneers_of_placement dropPolyEncoderAtom hpl)
        (fun _ _ => Nat.le_refl _) ?_
      intro desc calleeCc sig spec hmem hcc' hsig' hcall'
      simp only [cliSpqrDropPolyEnc_hints, List.mem_singleton] at hmem; subst hmem
      exact ⟨rfl, by
        simpa [ext, polyExt, rustDeallocSym, AtomSep.ObjLink.LinkPlacement.resolveTarget] using
          hCalls 0 1 calleeCc sig spec hcc' hsig' hcall'⟩
  refine abiCallOk_of_wpProgCall_gpr (sym := 1) (ccId := 0) (nArgs := 1) (nRets := 0)
    (tp := 0#64) hLinked (by rfl)
    (by dsimp only [stackOf, dropGlueFixedSpec]; exact Nat.le_refl _)
    (fun xs => ⌜xs = [ptr]⌝ ∗ PolyEncoderOwn m.Block ptr .full enc ∗ m.Heap physAvail slotsAvail)
    (fun _ _ => ptsToUninit ptr 0x190 ∗ m.Heap physAvail slotsAvail)
    (fun rb => by
      dsimp only [dropGlueFixedSpec, aapcs64GprVals]
      ipm enter as [pure hx0, hown, hheap]; ipm frame!)
    (fun _ _ => by dsimp only [dropGlueFixedSpec]; exact Entails.rfl)
    ?_ (by decide) (by decide)
  intro xs _
  ipm enter as [pers hctxP, pure hxs, hown, hheap]
  ipm ctx clear [hctxP]; subst hxs
  ipm update exists w0, exists bss, [pure hp, hw0, hflat, huHi] consuming hown by
    polyEncoderOwn_unpack_hdr8 m.Block ptr enc
  rcases hp with ⟨_, hlen16⟩
  ipm update hslice consuming hflat by flatVecSliceOwn_to_dropSliceReady m (ptr + 8#64) bss
  rw [hlen16]
  ipm exit
  refine wpProgCall_enter (A := arm64V4Arch) (lm := .erased) (mf := polyMidFn) rfl rfl fun ab _ => ?_
  dsimp only [polyMidFn, ProofLib.V4.wpFnTerm]
  let post : List Val → SepProp := fun rets =>
    |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic cliSpqrDropPolyEnc_l2.allocas ab ∗
      ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
        ptsToUninit ptr 0x190 ∗ m.Heap physAvail slotsAvail)
  change _ ⊢ polyWP 0
  ipm enter as [[_, [[hheap, hw0], huHi], hslice], halloca]
  ipm have [hslot0, hslice] consuming hslice by
    dropSliceReady_cons_at (ptr + 8#64) (ptr + BitVec.ofNat 64 32) 15
  ipm goal apply by ipm_cut_step
    (((|==> ptsToUninit ptr 32) ∗ m.Heap physAvail slotsAvail) -∗ polyWP 2) _
  ipm goal split left [hw0, hslot0, hheap]
  · ipm intro hk_slot
    ipm have exists cap0, exists buf0, exists len0, [pure hp0, hcap, hbuf, hlen, htail]
      consuming hslot0 by dropSlotReady_open m.Block 2 (ptr + 8#64)
    rcases hp0 with ⟨_, hcap0, _, hne0⟩
    by_cases hcz : cap0 = 0
    · subst hcz
      ipm ctx clear [htail]
      v5_ipm_do prog_steps_block
      ipm have huW consuming hw0 by ptsToU64_to_uninit ptr w0
      ipm have huS consuming [hcap, hbuf, hlen] by vecHdr24_to_uninit (ptr + 8#64) 0#64 buf0 len0
      ipm have hu32 consuming [huW, huS] by bupd_uninit_merge ptr 8 24
      ipm goal apply hyp hk_slot; ipm frame!
    · have hnz : (BitVec.ofNat 64 cap0 == 0#64) = false :=
        Bool.eq_false_iff.mpr fun h => hcz ((cap_ofNat64_eq_zero_iff hcap0).mp h)
      have htail_eq :
          (if cap0 = 0 then emp else ptsToUninit buf0 (cap0 * 2) ∗ m.Block buf0 (cap0 * 2)) =
            (ptsToUninit buf0 (cap0 * 2) ∗ m.Block buf0 (cap0 * 2)) := by
        simp [hcz]
      ipm have [hubuf, hblk] consuming htail by Entails.of_eq htail_eq
      v5_ipm_do (prog_steps_block; prog_branch_false by exact hnz)
      v5_ipm_do (prog_enter; prog_steps_block)
      have hExtCall : ext.calls 0 1 (deallocV4Spec m buf0 (cap0 * 2) physAvail slotsAvail) :=
        ⟨rfl, rfl, buf0, cap0 * 2, rfl⟩
      ipm exit
      refine wpProgOps_call_ext_gpr0
        (xs := [buf0, BitVec.ofNat 64 cap0 <<< 1, 2#64])
        (F := ptsToU64 ptr .full w0 ∗
          ptsToU64 (ptr + 8#64) .full (BitVec.ofNat 64 cap0) ∗
          ptsToU64 (ptr + 8#64 + 8#64) .full buf0 ∗
          ptsToU64 (ptr + 8#64 + 16#64) .full len0 ∗
          (((|==> ptsToUninit ptr 32) ∗ m.Heap physAvail slotsAvail) -∗ polyWP 2))
        rfl hExtCall rfl rfl ?_ ?_
      · ipm enter; ipm ctx norm; ipm frame!
      · ipm enter as [hheap, hw0, hcap, hbuf, hlen, hk_slot]
        dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList]
        ipm have huW consuming hw0 by ptsToU64_to_uninit ptr w0
        ipm have huS consuming [hcap, hbuf, hlen] by
          vecHdr24_to_uninit (ptr + 8#64) (BitVec.ofNat 64 cap0) buf0 len0
        ipm have hu32 consuming [huW, huS] by bupd_uninit_merge ptr 8 24
        ipm goal apply hyp hk_slot; ipm frame!
  ipm intro [hu32, hheap]
  ipm goal apply by drop_poly_enc_mid14 m ptr physAvail slotsAvail ab post 14 (Nat.le_refl _)
  ipm frame!
  ipm intro [hu368, hslice, hheap]
  ipm have [hslot15, hnil] consuming hslice by
    dropSliceReady_cons m.Block 2 (ptr + BitVec.ofNat 64 368) 0
  ipm ctx clear [hnil]
  ipm have exists cap_l, exists buf_l, exists len_l, [pure hp_l, hcap, hbuf, hlen, htail]
    consuming hslot15 by dropSlotReady_open m.Block 2 (ptr + BitVec.ofNat 64 368)
  rcases hp_l with ⟨_, hcap_l, _, hne_l⟩
  by_cases hcz : cap_l = 0
  · subst hcz
    ipm ctx clear [htail]
    v5_ipm_do (prog_steps_block; prog_enter)
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList,
      List.map, ProofLib.Arm64.V4.Bridges.matchGprList, post]
    ipm update hu15 consuming [hcap, hbuf, hlen] by
      vecHdr24_to_uninit (ptr + BitVec.ofNat 64 368) 0#64 buf_l len_l
    ipm update hu368 from hyp hu368
    ipm have hu392 := combine [hu368, hu15]
    ipm have hu400 := combine [hu392, huHi]
    ipm update intro; ipm frame!
  · have hnz : (BitVec.ofNat 64 cap_l == 0#64) = false :=
      Bool.eq_false_iff.mpr fun h => hcz ((cap_ofNat64_eq_zero_iff hcap_l).mp h)
    have htail_eq :
        (if cap_l = 0 then emp else ptsToUninit buf_l (cap_l * 2) ∗ m.Block buf_l (cap_l * 2)) =
          (ptsToUninit buf_l (cap_l * 2) ∗ m.Block buf_l (cap_l * 2)) := by
      simp [hcz]
    ipm have [hubuf, hblk] consuming htail by Entails.of_eq htail_eq
    v5_ipm_do (prog_steps_block; prog_branch_false by exact hnz)
    v5_ipm_do (prog_enter; prog_steps_block)
    have hExtCall : ext.calls 0 1 (deallocV4Spec m buf_l (cap_l * 2) physAvail slotsAvail) :=
      ⟨rfl, rfl, buf_l, cap_l * 2, rfl⟩
    ipm exit
    refine wpProgTerm_tailCall_ext_gpr0
      (xs := [buf_l, BitVec.ofNat 64 cap_l <<< 1, 2#64])
      (F := ptsToUninit (ptr + 0x188#64) 8 ∗
        ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic cliSpqrDropPolyEnc_l2.allocas ab ∗
        (|==> ptsToUninit ptr 368) ∗
        ptsToU64 (ptr + BitVec.ofNat 64 368) .full (BitVec.ofNat 64 cap_l) ∗
        ptsToU64 (ptr + BitVec.ofNat 64 368 + 8#64) .full buf_l ∗
        ptsToU64 (ptr + BitVec.ofNat 64 368 + 16#64) .full len_l)
      rfl hExtCall rfl rfl ?_ ?_
    · ipm enter; ipm ctx norm; ipm frame!
    · ipm enter as [hheap, huHi, halloca, hu368, hcap, hbuf, hlen]
      dsimp only [post, ProofLib.Arm64.V4.Bridges.matchGprList]
      ipm update hu15 consuming [hcap, hbuf, hlen] by
        vecHdr24_to_uninit (ptr + BitVec.ofNat 64 368) (BitVec.ofNat 64 cap_l) buf_l len_l
      ipm update hu368 from hyp hu368
      ipm have hu392 := combine [hu368, hu15]
      ipm have hu400 := combine [hu392, huHi]
      ipm update intro; ipm frame!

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
