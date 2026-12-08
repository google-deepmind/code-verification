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
import GeneratedLean.VDec.CliSpqrDropSliceChainEpochDecomp
import GeneratedLean.VDec.CliSpqrDropUcCt1SentDecomp

/-! # `libsignal_cli_ratchet` `[ChainEpoch]` & `unchunked::Ct1Sent` Drop Glues (`Cli.SpqrSendDropLeaf`) — [LibsignalBinary](../../../README.md) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Entails emp ptsToU64 ptsToUninit
  emp_sepConj ptsToUninit_zero
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSpec CallSig)
open AtomSep.IPM (ptsToU64_to_uninit ptsToUninit_merge)
open VDec.Lift (FrameLayout)
open CryptoGames.LibsignalSession (ShaCompress)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (ChainEpoch ChainEpochDirection spqrAuthApi)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  dropSliceChainEpochAtom dropUnchunkedCt1SentAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  ChainEpochDirOwn ChainEpochOwn ChainEpochSliceOwn AuthenticatorOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (UnchunkedCt1SentOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  DeallocOk freeBlockNoRefundCallSpec dealloc_no_refund_fnSpecAt
  dropGlueFixedSpec dropGlueCallSpec
  dropSliceChainEpochFixedSpec dropSliceChainEpochCallSpec dropSliceChainEpochEmptySpec
  atomVeneers_of_placement DropSlotReady DropSliceReady
  byteVecOwn_to_dropSlotReady bvec5_to_slice ipm_cut_step dropSlotReady_open
  dropSliceReady_cons dropSliceReady_cons_at vecHdr24_to_uninit
  pair_u32_pad4_to_uninit8 cap_ofNat64_eq_zero_iff ofNat64_sub_one
)
open GeneratedLean.VDec.CliSpqrDropSliceChainEpochDecomp (
  cliSpqrDropSliceChainEpochMachCFG cliSpqrDropSliceChainEpochHints
  cliSpqrDropSliceChainEpochIR cliSpqrDropSliceChainEpoch_decompiled
)
open GeneratedLean.VDec.CliSpqrDropUcCt1SentDecomp (
  cliSpqrDropUcCt1SentMachCFG cliSpqrDropUcCt1SentHints
  cliSpqrDropUcCt1SentIR cliSpqrDropUcCt1Sent_decompiled
)

/-! ## 1. Shared V2 Ownership Unpackers & Linear Slot-Drop Helper -/

private theorem chainEpochDir_to_dropSlots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (p : BitVec 64) (ced : ChainEpochDirection) :
    ChainEpochDirOwn m.Block p .full ced ⊢
      |==> (DropSlotReady m.Block 1 p ∗ DropSlotReady m.Block 1 (p + 0x18#64) ∗ ptsToUninit (p + 0x30#64) 8) := by
  iStart as hdir
  dsimp only [ChainEpochDirOwn]
  iDestruct hdir as ⟨%pad, [%hp [h0 [h1 [hctr hpadP]]]]⟩
  rcases hp with ⟨_, hpad⟩
  iMod (byteVecOwn_to_dropSlotReady m p ced.next) with [h0] as hs0
  iMod (byteVecOwn_to_dropSlotReady m (p + 0x18#64) ced.prev.data) with [h1] as hs1
  have h2 := pair_u32_pad4_to_uninit8 (p + 0x30#64) ced.ctr pad hpad
  rw [show (p + 0x30#64) + 4#64 = p + 0x34#64 by bv_omega] at h2
  iMod (h2) with [hctr hpadP] as hu8
  iModIntro; iFrame!

private theorem chainEpochOwn_to_dropSlots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (p : BitVec 64) (e : ChainEpoch) :
    ChainEpochOwn m.Block p .full e ⊢
      |==> (DropSlotReady m.Block 1 p ∗ DropSlotReady m.Block 1 (p + 0x18#64) ∗
        ptsToUninit (p + 0x30#64) 8 ∗ DropSlotReady m.Block 1 (p + 0x38#64) ∗
        DropSlotReady m.Block 1 (p + 0x50#64) ∗ ptsToUninit (p + 0x68#64) 8) := by
  iStart as hce
  dsimp only [ChainEpochOwn]
  iDestruct hce as [%_hbnd [hsend hrecv]]
  iMod (chainEpochDir_to_dropSlots m p e.send) with [hsend] as [hs0 [hs1 hu0]]
  iMod (chainEpochDir_to_dropSlots m (p + 0x38#64) e.recv) with [hrecv] as [hs2 [hs3 hu1]]
  rw [show (p + 0x38#64) + 0x18#64 = p + 0x50#64 by bv_omega,
      show (p + 0x38#64) + 0x30#64 = p + 0x68#64 by bv_omega]
  iModIntro; iFrame!

private theorem uninit_112_merge (p : BitVec 64) :
    (ptsToUninit p 24 ∗ ptsToUninit (p + 0x18#64) 24 ∗ ptsToUninit (p + 0x30#64) 8 ∗
      ptsToUninit (p + 0x38#64) 24 ∗ ptsToUninit (p + 0x50#64) 24 ∗ ptsToUninit (p + 0x68#64) 8) ⊢
      ptsToUninit p 112 := by
  iStart as [h0 [h1 [h2 [h3 [h4 h5]]]]]
  iDestruct (ptsToUninit_merge (addr := p) (m := 24) (n := 24)) with [h0 h1] as h48
  iDestruct (ptsToUninit_merge (addr := p) (m := 48) (n := 8)) with [h48 h2] as h56
  iDestruct (ptsToUninit_merge (addr := p) (m := 56) (n := 24)) with [h56 h3] as h80
  iDestruct (ptsToUninit_merge (addr := p) (m := 80) (n := 24)) with [h80 h4] as h104
  iDestruct (ptsToUninit_merge (addr := p) (m := 104) (n := 8)) with [h104 h5] as h112
  iExact h112

-- Shared linear slot-drop step: consumes `hslot` + `hheap`, joins at `joinGoal`, introduces `[$huOut hheap]`.
set_option hygiene false in
local macro "wp_drop_slot_to_norm" hslot:ident "," slotAddr:term "," huOut:ipat "," joinGoal:term ","
    preNorm:tactic "," callNorm:tactic : tactic =>
  `(tactic| (
    iApply (ipm_cut_step ((ptsToUninit $slotAddr 24 ∗ m.Heap physAvail slotsAvail) -∗ $joinGoal) _)
    iSplitL [$hslot hheap]
    · iIntros hk_slot
      iRename $hslot to hslot_cur
      iDestruct (dropSlotReady_open m.Block 1 $slotAddr) with [hslot_cur] as
        ⟨%cap_s, %buf_s, %len_s, [%hp_s [hcap [hbuf [hlen htail]]]]⟩
      rcases hp_s with ⟨_h24, hcap63, _hr63, hne_s⟩
      dsimp only [ptsToU64]
      wp_steps; $preNorm
      wp_branch hcbz
      · rcases (cap_ofNat64_eq_zero_iff hcap63).mp hcbz with rfl
        try simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
        iMod (vecHdr24_to_uninit $slotAddr 0#64 buf_s len_s) with [hcap hbuf hlen] as hu_s
        iClear htail; iApply hk_slot; iFrame!
      · have hc_ne : cap_s ≠ 0 := by rintro rfl; simp at hcbz
        simp only [hc_ne, ↓reduceIte, Nat.mul_one]
        iDestruct htail as [hbu hblk]
        wp_steps; $callNorm
        iDestruct (dealloc_no_refund_fnSpecAt m buf_s cap_s physAvail slotsAvail deallocSN hdealloc) with [#hctx] as #hfree
        wp_call (freeBlockNoRefundCallSpec m.Heap m.Block buf_s cap_s physAvail slotsAvail deallocSN)
        dsimp only [freeBlockNoRefundCallSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD,
          AtomSep.ABI.V2.AbiVal.as64]
        iSplitL [hbu hblk hheap]
        · iFrame!
        · iIntros hheap; iClear hfree
          try simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
          iMod (vecHdr24_to_uninit $slotAddr (BitVec.ofNat 64 cap_s) buf_s len_s) with [hcap hbuf hlen] as hu_s
          wp_steps; wp_jump; iApply hk_slot; iFrame!
    iIntros [$huOut hheap]))

set_option hygiene false in
local macro "wp_drop_slot_to" hslot:ident "," slotAddr:term "," huOut:ipat "," joinGoal:term : tactic =>
  `(tactic| (
    iApply (ipm_cut_step ((ptsToUninit $slotAddr 24 ∗ m.Heap physAvail slotsAvail) -∗ $joinGoal) _)
    iSplitL [$hslot hheap]
    · iIntros hk_slot
      iRename $hslot to hslot_cur
      iDestruct (dropSlotReady_open m.Block 1 $slotAddr) with [hslot_cur] as
        ⟨%cap_s, %buf_s, %len_s, [%hp_s [hcap [hbuf [hlen htail]]]]⟩
      rcases hp_s with ⟨_h24, hcap63, _hr63, hne_s⟩
      dsimp only [ptsToU64]
      wp_steps; wp_branch hcbz
      · rcases (cap_ofNat64_eq_zero_iff hcap63).mp hcbz with rfl
        try simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
        iMod (vecHdr24_to_uninit $slotAddr 0#64 buf_s len_s) with [hcap hbuf hlen] as hu_s
        iClear htail; iApply hk_slot; iFrame!
      · have hc_ne : cap_s ≠ 0 := by rintro rfl; simp at hcbz
        simp only [hc_ne, ↓reduceIte, Nat.mul_one]
        iDestruct htail as [hbu hblk]
        wp_steps
        iDestruct (dealloc_no_refund_fnSpecAt m buf_s cap_s physAvail slotsAvail deallocSN hdealloc) with [#hctx] as #hfree
        wp_call (freeBlockNoRefundCallSpec m.Heap m.Block buf_s cap_s physAvail slotsAvail deallocSN)
        dsimp only [freeBlockNoRefundCallSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD,
          AtomSep.ABI.V2.AbiVal.as64]
        iSplitL [hbu hblk hheap]
        · iFrame!
        · iIntros hheap; iClear hfree
          try simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
          iMod (vecHdr24_to_uninit $slotAddr (BitVec.ofNat 64 cap_s) buf_s len_s) with [hcap hbuf hlen] as hu_s
          wp_steps; wp_jump; iApply hk_slot; iFrame!
    iIntros [$huOut hheap]))

/-! ## 2. `drop_in_place<[spqr::chain::ChainEpoch]>` (`dropSliceChainEpochAtom`, `34i`) -/

private theorem drop_ce_one_elem {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail deallocSN : Nat)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List VDec.IR.Val → SepProp)
    (e : ChainEpoch) (elemPtr lenWord : BitVec 64) :
    (ctx ∗ ChainEpochOwn m.Block elemPtr .full e ∗ m.Heap physAvail slotsAvail ∗
      ((ptsToUninit elemPtr 112 ∗ m.Heap physAvail slotsAvail) -∗
        VDec.V2.wpBlock onExit
          (VDec.V2.CallCfg.ofFn pl cliSpqrDropSliceChainEpochMachCFG cliSpqrDropSliceChainEpochHints deallocSN)
          cliSpqrDropSliceChainEpochIR ab post 2
          [.i64 lenWord, .i64 (elemPtr + 0x38#64)] tailPost)) ⊢
    VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropSliceChainEpochMachCFG cliSpqrDropSliceChainEpochHints deallocSN)
      cliSpqrDropSliceChainEpochIR ab post 3
      [.i64 (elemPtr + 0x38#64), .i64 lenWord] tailPost := by
  have h0 : BitVec.ofNat 64 (56 + 18446744073709551560) = 0#64 := by decide
  have h8 : BitVec.ofNat 64 (56 + 18446744073709551568) = 8#64 := by decide
  have h24 : BitVec.ofNat 64 (56 + 18446744073709551584) = 24#64 := by decide
  have h32 : BitVec.ofNat 64 (56 + 18446744073709551592) = 32#64 := by decide
  iStart as [#hctx [hce [hheap hk]]]
  iMod (chainEpochOwn_to_dropSlots m elemPtr e) with [hce] as [hs0 [hs1 [hu0 [hs2 [hs3 hu1]]]]]
  wp_drop_slot_to_norm hs0, elemPtr, huS0,
    (VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropSliceChainEpochMachCFG cliSpqrDropSliceChainEpochHints deallocSN)
      cliSpqrDropSliceChainEpochIR ab post 5 [.i64 (elemPtr + 0x38#64), .i64 lenWord] tailPost),
    (simp only [h0, BitVec.add_zero]; wp_steps),
    (simp only [h8]; wp_steps)
  wp_drop_slot_to_norm hs1, (elemPtr + 0x18#64), huS1,
    (VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropSliceChainEpochMachCFG cliSpqrDropSliceChainEpochHints deallocSN)
      cliSpqrDropSliceChainEpochIR ab post 7 [.i64 (elemPtr + 0x38#64), .i64 lenWord] tailPost),
    (simp only [h24]; wp_steps),
    (simp only [h32]; wp_steps)
  wp_drop_slot_to hs2, (elemPtr + 0x38#64), huS2,
    (VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropSliceChainEpochMachCFG cliSpqrDropSliceChainEpochHints deallocSN)
      cliSpqrDropSliceChainEpochIR ab post 9 [.i64 (elemPtr + 0x38#64), .i64 lenWord] tailPost)
  wp_drop_slot_to hs3, (elemPtr + 0x50#64), huS3,
    (VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropSliceChainEpochMachCFG cliSpqrDropSliceChainEpochHints deallocSN)
      cliSpqrDropSliceChainEpochIR ab post 2 [.i64 lenWord, .i64 (elemPtr + 0x38#64)] tailPost)
  iDestruct (uninit_112_merge elemPtr) with [huS0 huS1 hu0 huS2 huS3 hu1] as hu112
  iApply hk; iFrame!

private theorem drop_ce_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail deallocSN : Nat)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (ab : VDec.IR.AllocaId → BitVec 64) (post tailPost : List VDec.IR.Val → SepProp) :
    ∀ (rest : List ChainEpoch) (e : ChainEpoch) (elemPtr : BitVec 64),
      (e :: rest).length < 2 ^ 63 → elemPtr.toNat + (e :: rest).length * 112 ≤ 2 ^ 64 →
      (ctx ∗ ChainEpochOwn m.Block elemPtr .full e ∗
        ChainEpochSliceOwn m.Block (elemPtr + 0x70#64) .full rest ∗ m.Heap physAvail slotsAvail ∗
        ((ptsToUninit elemPtr ((e :: rest).length * 112) ∗ m.Heap physAvail slotsAvail) -∗ post [])) ⊢
      VDec.V2.wpBlock onExit
        (VDec.V2.CallCfg.ofFn pl cliSpqrDropSliceChainEpochMachCFG cliSpqrDropSliceChainEpochHints deallocSN)
        cliSpqrDropSliceChainEpochIR ab post 3
        [.i64 (elemPtr + 0x38#64), .i64 (BitVec.ofNat 64 (e :: rest).length)] tailPost := by
  intro rest
  induction rest with
  | nil =>
    intro e elemPtr _ _
    iStart as [#hctx [hce [hrest [hheap hk]]]]
    iClear hrest
    iApply (drop_ce_one_elem m physAvail slotsAvail deallocSN hdealloc ab post tailPost e elemPtr 1#64)
    iFrame!
    iIntros [hu112 hheap]
    wp_steps; wp_branch heq
    · wp_steps; wp_jump; wp_steps; wp_ret_raw
      iApply hk; iFrame!
    · exfalso; simp only [AtomSep.conditionHolds_EQ_subPState] at heq; simp at heq
  | cons e2 rest2 ih =>
    intro e elemPtr hlen hbnd
    iStart as [#hctx [hce [hrest [hheap hk]]]]
    iApply (drop_ce_one_elem m physAvail slotsAvail deallocSN hdealloc ab post tailPost e elemPtr
      (BitVec.ofNat 64 (e :: e2 :: rest2).length))
    iFrame!
    iIntros [hu112 hheap]
    wp_steps; wp_branch heq
    · exfalso
      simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at heq
      have hnat := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at hnat
      rw [Nat.mod_eq_of_lt (by simp at hlen; omega)] at hnat; simp at hnat
    · have hnext_bd : (elemPtr + 0x70#64).toNat + (e2 :: rest2).length * 112 ≤ 2 ^ 64 := by
        simp only [List.length_cons] at hbnd ⊢
        have hadd : (elemPtr + 0x70#64).toNat = elemPtr.toNat + 112 := by
          rw [BitVec.toNat_add]; change (elemPtr.toNat + 112) % 2 ^ 64 = elemPtr.toNat + 112
          exact Nat.mod_eq_of_lt (by omega)
        omega
      have hsub : BitVec.ofNat 64 (e :: e2 :: rest2).length - 1#64 = BitVec.ofNat 64 (e2 :: rest2).length := by
        simpa [List.length_cons] using ofNat64_sub_one (n := (e :: e2 :: rest2).length) (by simp) (by omega)
      rw [hsub, show elemPtr + BitVec.ofNat 64 (56 + 112) = (elemPtr + 0x70#64) + 0x38#64 by bv_omega]
      dsimp only [ChainEpochSliceOwn]
      iDestruct hrest as [hce2 hrest2]
      iApply (ih e2 (elemPtr + 0x70#64) (by simp at hlen ⊢; omega) hnext_bd)
      iFrame!
      iIntros [huRest hheap']
      iDestruct (ptsToUninit_merge (addr := elemPtr) (m := 112) (n := (e2 :: rest2).length * 112))
        with [hu112 huRest] as huAll
      have hmul : 112 + (e2 :: rest2).length * 112 = (e :: e2 :: rest2).length * 112 := by simp; omega
      rw [hmul]
      iApply hk; iFrame!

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
  refine VDec.V2.liftFn_abiCallOk_decompiled_withMaxCalleeStack
    dropSliceChainEpochAtom cliSpqrDropSliceChainEpochMachCFG cliSpqrDropSliceChainEpochHints
    cliSpqrDropSliceChainEpochIR
    (dropSliceChainEpochCallSpec m.Heap m.Block basePtr es physAvail slotsAvail (32 + deallocSN))
    deallocSN hcode (atomVeneers_of_placement dropSliceChainEpochAtom hpl)
    cliSpqrDropSliceChainEpoch_decompiled ?_
    (hstack := by dsimp only [dropSliceChainEpochCallSpec, CallSpec.fn2_void, CallSig.c, cliSpqrDropSliceChainEpochHints])
    (hchkShape := by dsimp only [dropSliceChainEpochCallSpec, CallSpec.fn2_void, CallSig.c]; decide)
  v2_start as [#hctx hpre]
  dsimp only [dropSliceChainEpochCallSpec, CallSpec.fn2_void, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iDestruct hpre as [%hp [hslice hheap]]
  rcases hp with ⟨hx0, hx1, hlen, hbnd⟩
  subst a0 a1
  cases es with
  | nil =>
    wp_steps; wp_branch hcbz
    · wp_steps; wp_ret_raw
      simp only [ChainEpochSliceOwn, List.length_nil, Nat.zero_mul, ptsToUninit_zero]
      iFrame!
    · exfalso; simp at hcbz
  | cons e rest =>
    wp_steps; wp_branch hcbz
    · exfalso; simp only [List.length_cons] at hlen hcbz
      have := (cap_ofNat64_eq_zero_iff (by omega)).mp hcbz; omega
    · wp_steps; wp_jump
      dsimp only [ChainEpochSliceOwn]
      iDestruct hslice as [hce hrest]
      iApply (drop_ce_loop m physAvail slotsAvail deallocSN hdealloc allocaBase _ _ rest e basePtr hlen hbnd)
      iFrame!
      iIntros [hu hh]; iFrame!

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
    iStart as [%hp hheap]; rcases hp with ⟨hx0, hx1⟩; iFrame!
    exact ⟨hx0, hx1, by simpa using Nat.le_of_lt basePtr.isLt⟩
  · dsimp only [dropSliceChainEpochEmptySpec, dropSliceChainEpochFixedSpec]
    simp only [List.length_nil, Nat.zero_mul, ptsToUninit_zero, emp_sepConj]; exact Entails.rfl

/-! ## 3. `drop_in_place<unchunked::send_ct::Ct1Sent>` (`dropUnchunkedCt1SentAtom`, `34i`) -/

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
  refine VDec.V2.liftFn_abiCallOk_decompiled_withMaxCalleeStack
    dropUnchunkedCt1SentAtom cliSpqrDropUcCt1SentMachCFG cliSpqrDropUcCt1SentHints
    cliSpqrDropUcCt1SentIR
    (dropGlueCallSpec m.Heap ptr 0x80 (UnchunkedCt1SentOwn m.Block ptr .full u) physAvail slotsAvail (32 + deallocSN))
    deallocSN hcode (atomVeneers_of_placement dropUnchunkedCt1SentAtom hpl)
    cliSpqrDropUcCt1Sent_decompiled ?_
    (hstack := by dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSig.c, cliSpqrDropUcCt1SentHints])
    (hchkShape := by dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSig.c]; decide)
  v2_start as [#hctx hpre]
  dsimp only [dropGlueCallSpec, CallSpec.fn1_void, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64]
  iDestruct hpre as [%hx0 [hown hheap]]
  subst a0
  dsimp only [UnchunkedCt1SentOwn, AuthenticatorOwn]
  iDestruct hown as [%_hbnd128 [[%_hauth [hv0 hv1]] [hv2 [hv3 [hv4 hep]]]]]
  iMod (bvec5_to_slice m ptr u.auth.rootKey u.auth.macKey u.hdr u.es u.ct1) with [hv0 hv1 hv2 hv3 hv4] as hslice
  iMod (ptsToU64_to_uninit (ptr + 120#64) u.epoch) with [hep] as hep8
  iDestruct (dropSliceReady_cons_at ptr (ptr + 24#64) 4) with [hslice] as [hslot0 hslice]
  wp_drop_slot_to hslot0, ptr, hu0,
    (VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropUcCt1SentMachCFG cliSpqrDropUcCt1SentHints deallocSN)
      cliSpqrDropUcCt1SentIR allocaBase (fun _ => (ptsToUninit ptr 128 ∗ m.Heap physAvail slotsAvail) ∗ emp)
      2 [.i64 ptr] (fun _ => ptsToUninit ptr 128 ∗ m.Heap physAvail slotsAvail))
  iDestruct (dropSliceReady_cons_at (ptr + 24#64) (ptr + 48#64) 3) with [hslice] as [hslot1 hslice]
  wp_drop_slot_to hslot1, (ptr + 24#64), hu1,
    (VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropUcCt1SentMachCFG cliSpqrDropUcCt1SentHints deallocSN)
      cliSpqrDropUcCt1SentIR allocaBase (fun _ => (ptsToUninit ptr 128 ∗ m.Heap physAvail slotsAvail) ∗ emp)
      4 [.i64 ptr] (fun _ => ptsToUninit ptr 128 ∗ m.Heap physAvail slotsAvail))
  iDestruct (dropSliceReady_cons_at (ptr + 48#64) (ptr + 72#64) 2) with [hslice] as [hslot2 hslice]
  wp_drop_slot_to hslot2, (ptr + 48#64), hu2,
    (VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropUcCt1SentMachCFG cliSpqrDropUcCt1SentHints deallocSN)
      cliSpqrDropUcCt1SentIR allocaBase (fun _ => (ptsToUninit ptr 128 ∗ m.Heap physAvail slotsAvail) ∗ emp)
      6 [.i64 ptr] (fun _ => ptsToUninit ptr 128 ∗ m.Heap physAvail slotsAvail))
  iDestruct (dropSliceReady_cons_at (ptr + 72#64) (ptr + 96#64) 1) with [hslice] as [hslot3 hslice]
  wp_drop_slot_to hslot3, (ptr + 72#64), hu3,
    (VDec.V2.wpBlock onExit
      (VDec.V2.CallCfg.ofFn pl cliSpqrDropUcCt1SentMachCFG cliSpqrDropUcCt1SentHints deallocSN)
      cliSpqrDropUcCt1SentIR allocaBase (fun _ => (ptsToUninit ptr 128 ∗ m.Heap physAvail slotsAvail) ∗ emp)
      8 [.i64 ptr] (fun _ => ptsToUninit ptr 128 ∗ m.Heap physAvail slotsAvail))
  iDestruct (dropSliceReady_cons m.Block 1 (ptr + 96#64) 0) with [hslice] as [hslot4 hnil]
  iClear hnil
  iDestruct (dropSlotReady_open m.Block 1 (ptr + 96#64)) with [hslot4] as
    ⟨%capL, %bufL, %lenL, [%hpL [hcap [hbuf [hlen htail]]]]⟩
  rcases hpL with ⟨_h24, hcapL, _hrL, hneL⟩
  dsimp only [ptsToU64]
  wp_steps; wp_branch hcbzL
  · rcases (cap_ofNat64_eq_zero_iff hcapL).mp hcbzL with rfl
    try simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
    iMod (vecHdr24_to_uninit (ptr + 96#64) 0#64 bufL lenL) with [hcap hbuf hlen] as hu4
    iClear htail
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 24) (n := 24)) with [hu0 hu1] as hu48
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 48) (n := 24)) with [hu48 hu2] as hu72
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 72) (n := 24)) with [hu72 hu3] as hu96
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 96) (n := 24)) with [hu96 hu4] as hu120
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 120) (n := 8)) with [hu120 hep8] as hu128
    wp_steps; wp_ret
  · have hcL : capL ≠ 0 := by rintro rfl; simp at hcbzL
    simp only [hcL, ↓reduceIte, Nat.mul_one]
    iDestruct htail as [hbu hblk]
    wp_steps
    try simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
    iMod (vecHdr24_to_uninit (ptr + 96#64) (BitVec.ofNat 64 capL) bufL lenL) with [hcap hbuf hlen] as hu4
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 24) (n := 24)) with [hu0 hu1] as hu48
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 48) (n := 24)) with [hu48 hu2] as hu72
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 72) (n := 24)) with [hu72 hu3] as hu96
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 96) (n := 24)) with [hu96 hu4] as hu120
    iDestruct (ptsToUninit_merge (addr := ptr) (m := 120) (n := 8)) with [hu120 hep8] as hu128
    iDestruct (dealloc_no_refund_fnSpecAt m bufL capL physAvail slotsAvail deallocSN hdealloc) with [#hctx] as #hfree
    wp_tail_call (freeBlockNoRefundCallSpec m.Heap m.Block bufL capL physAvail slotsAvail deallocSN)
    · dsimp only [freeBlockNoRefundCallSpec, CallSpec.fn3_void, CallSig.c, cliSpqrDropUcCt1SentHints]; omega
    · dsimp only [freeBlockNoRefundCallSpec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD,
        AtomSep.ABI.V2.AbiVal.as64, cliSpqrDropUcCt1SentIR]
      iSplitL [hbu hblk hheap]
      · iFrame!
      · iSplitL []
        · iFrame!
        · iIntros %_rv hheap; iModIntro; iFrame!

end LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf
