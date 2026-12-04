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
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropStates -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainCleanup -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom

/-!
# `Chain::send_key` Error & `VecDeque<ChainEpoch>` Ring-Buffer Cleanup (`Cli.SpqrSendChainRingCleanup`)

Proves `0-sorry` the `Chain::send_key` error path (`0x0d9c..0x0df0 -> 0x0f74..0x11e0 -> 0x11e4`) across all
three `VecDeque<ChainEpoch>` layouts in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendChainRingCleanup

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs Reaches StackBelow regsOwn emp
  ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append sepConj_assoc sepExists_sepConj_left)
open Carbon.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem Error Chain PqRatchetState States
  spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith send)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn ChainEpochSliceOwn VecDequeChainEpochOwn
  ChainOwn OptVersionNegotiationPBOwn SpqrErrorOwn SendKeyResultOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (StatesOwn SendResultOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad spqrSendTapeAfter)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (spqrSendNextPtrAfter)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (DeallocOk freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok dropGlueFixedSpec_frameX16 dropGlueFixedSpec_frameX30
  dropSliceChainEpochFixedSpec_frameX16 dropSliceChainEpochFixedSpec_frameX30
  dropSliceChainEpochEmptySpec_frameX16 dropSliceChainEpochEmptySpec_frameX30
  reclaim_byteVec_buf cap_ofNat64_eq_zero_iff reaches_open_byteVec reaches_forget_ptsTo
  reaches_merge_uninit reaches_forget_u64 reaches_forget_vecHdr24)
open LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf (drop_slice_chain_epoch_fixed_ok drop_slice_chain_epoch_empty_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendDropStates (drop_states_fixed_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (SimdCalleeSaved SavedCalleeRegsOwn SendExitPost SendDropExitAt11fc ChainSlotAt0x60)
open LibsignalBinary.Proofs.Cli.SpqrSendChainLayout (ctx_spqr_send_code leBytes64_word64_exact
  SpqrErrorRest spqrErrorOwn_to_raw24 sendResultOwn_err_of_raw24)
open LibsignalBinary.Proofs.Cli.SpqrSendChainCleanup (reaches_pull reaches_to_ctx_regs
  reaches_bupd_at reaches_entails_at simdCalleeSaved_step cleanup_11e4_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  checkSubCodeAtom shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_no_veneers
  liftAtomOk liftSymOk reaches_with_subAtom exit_subAtom encSub1004Atom encSub1004Atom_ok
)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueFixedSpec_frameX16 dropGlueFixedSpec_frameX30
  dropSliceChainEpochFixedSpec_frameX16 dropSliceChainEpochFixedSpec_frameX30
  dropSliceChainEpochEmptySpec_frameX16 dropSliceChainEpochEmptySpec_frameX30

/-! ## 1. Byte-Slice & Unsigned-Carry Helpers -/

private theorem leBytes32_word32_exact {xs : List (BitVec 8)} (h : xs.length = 4) :
    leBytes32 (word32OfBytesLE xs 0) = xs := by
  rw [Carbon.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

private theorem split_24_4_4_8_8 (p : BitVec 64) {bs : List (BitVec 8)} (h24 : bs.length = 24) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 4) ∗
       ptsTo (p + 4#64) .full ((bs.drop 4).take 4) ∗
       ptsTo (p + 8#64) .full ((bs.drop 8).take 8) ∗
       ptsTo (p + 16#64) .full (bs.drop 16)) := by
  have hs16 : bs = bs.take 16 ++ bs.drop 16 := (List.take_append_drop 16 _).symm
  have hs8 : bs.take 16 = bs.take 8 ++ (bs.drop 8).take 8 := by
    rw [← List.take_append_drop 8 (bs.take 16), List.take_take, Nat.min_eq_left (by omega),
      List.drop_take]
  have hs4 : bs.take 8 = bs.take 4 ++ (bs.drop 4).take 4 := by
    rw [← List.take_append_drop 4 (bs.take 8), List.take_take, Nat.min_eq_left (by omega),
      List.drop_take]
  conv_lhs => rw [hs16, hs8, hs4]
  have a1 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := (bs.take 4 ++ (bs.drop 4).take 4) ++ (bs.drop 8).take 8)
    (bs2 := bs.drop 16) (by simp [h24])
  rw [show ((bs.take 4 ++ (bs.drop 4).take 4) ++ (bs.drop 8).take 8).length = 16 by simp [h24]] at a1
  have a2 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := bs.take 4 ++ (bs.drop 4).take 4)
    (bs2 := (bs.drop 8).take 8) (by simp [h24])
  rw [show (bs.take 4 ++ (bs.drop 4).take 4).length = 8 by simp [h24]] at a2
  have a3 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := bs.take 4) (bs2 := (bs.drop 4).take 4) (by simp [h24])
  rw [show (bs.take 4).length = 4 by simp [h24]] at a3
  rw [a1, a2, a3]
  apply Entails.antisymm <;> sep_perm

attribute [local irreducible]
  CliSpqrSendLoadedCtx coinsTapePad spqrSendTapeAfter spqrSendNextPtrAfter send
set_option maxRecDepth 100000

private theorem split_sret72_stp (sretPtr : BitVec 64) {bs : List (BitVec 8)} (h72 : bs.length = 0x48) :
    ptsTo sretPtr .full bs =
      (ptsTo sretPtr .full (bs.take 8) ∗
       ptsTo (sretPtr + 8#64) .full ((bs.drop 8).take 8) ∗
       ptsTo (sretPtr + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (sretPtr + 32#64) .full (bs.drop 32)) := by
  have hs32 : bs = bs.take 32 ++ bs.drop 32 := (List.take_append_drop 32 _).symm
  have hs8 : bs.take 32 = bs.take 8 ++ (bs.drop 8).take 24 := by
    rw [← List.take_append_drop 8 (bs.take 32), List.take_take, Nat.min_eq_left (by omega),
      List.drop_take]
  have hs16 : (bs.drop 8).take 24 = (bs.drop 8).take 8 ++ (bs.drop 16).take 16 := by
    rw [← List.take_append_drop 8 ((bs.drop 8).take 24), List.take_take,
      Nat.min_eq_left (by omega), List.drop_take, List.drop_drop]
  conv_lhs => rw [hs32, hs8, hs16]
  have a1 := ptsTo_append (addr := sretPtr) (dq := .full)
    (bs1 := bs.take 8 ++ ((bs.drop 8).take 8 ++ (bs.drop 16).take 16)) (bs2 := bs.drop 32)
    (by simp [h72])
  rw [show (bs.take 8 ++ ((bs.drop 8).take 8 ++ (bs.drop 16).take 16)).length = 32 by simp [h72]] at a1
  have a2 := ptsTo_append (addr := sretPtr) (dq := .full)
    (bs1 := bs.take 8) (bs2 := (bs.drop 8).take 8 ++ (bs.drop 16).take 16) (by simp [h72])
  rw [show (bs.take 8).length = 8 by simp [h72]] at a2
  have a3 := ptsTo_append (addr := sretPtr + 8#64) (dq := .full)
    (bs1 := (bs.drop 8).take 8) (bs2 := (bs.drop 16).take 16) (by simp [h72])
  rw [show ((bs.drop 8).take 8).length = 8 by simp [h72],
      show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega] at a3
  rw [a1, a2, a3]
  apply Entails.antisymm <;> sep_perm

private theorem regsOwn_set_sp_x19_x20 (r : MachineRegs) (sp v19 v20 : BitVec 64)
    (hsp : r.sp = sp) (h19 : r.x19 = v19) (h20 : r.x20 = v20) :
    regsOwn r = regsOwn { r with sp := sp, x19 := v19, x20 := v20 } := by
  congr 1; cases r; dsimp only at hsp h19 h20 ⊢; subst hsp h19 h20; rfl

private theorem bv_lt_of_nat_lt {a b : Nat} (hlt : a < b) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a < BitVec.ofNat 64 b) = true :=
  decide_eq_true (by rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb]; exact hlt)

private theorem bv_le_iff_nat_le {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) = true ↔ a ≤ b := by
  rw [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem reaches_to_subCtx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (ca ctx : SepProp) {rb : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ca ∗ (ctx ∗ (regsOwn rb ∗ R))) (hk : Reaches onExit pc ((ca ∗ ctx) ∗ (regsOwn rb ∗ R)) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by rw [← sepConj_assoc]; exact Entails.rfl)) hk

private theorem reaches_exit_sub {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {P rest : SepProp} {post : BitVec 64 → SepProp}
    (subAtom : CodeAtom) (startOff : Nat) (ctx : SepProp) {pcSub : BitVec 64} (targetOff : BitVec 64)
    (hperm : P ⊢ CodeAtomLoaded subAtom (shiftAtomPl pl spqrSendCoinsAtom.id subAtom.id startOff) ∗ (ctx ∗ rest))
    (hpc : pcSub = pl.atomAddr spqrSendCoinsAtom.id + targetOff)
    (hk : Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + targetOff) (ctx ∗ rest) post) : Reaches onExit pcSub P post := by
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hperm (Carbon.sepConj_elim_right _ _)) hk

private def ringSub0d9cAtom : CodeAtom :=
  { id := { unit := "__spqr_send_ring_sub", idx := 0x0d9c }, align := 4,
    bytes := [
      0xe8#8, 0x63#8, 0x52#8, 0xb9#8, 0xf8#8, 0x6b#8, 0x52#8, 0xb9#8, 0x08#8, 0x07#8, 0x00#8, 0x36#8, 0xe9#8, 0x3b#8, 0x49#8, 0xf9#8, 0xea#8, 0x3f#8, 0x49#8, 0xf9#8,
      0xe8#8, 0x6f#8, 0x52#8, 0xb9#8, 0xf5#8, 0xcb#8, 0x42#8, 0xf9#8, 0x69#8, 0x2a#8, 0x01#8, 0xa9#8, 0xe9#8, 0xd7#8, 0x42#8, 0xf9#8, 0x78#8, 0x22#8, 0x01#8, 0x29#8,
      0x08#8, 0x00#8, 0x80#8, 0x92#8, 0x68#8, 0x02#8, 0x00#8, 0xf9#8, 0x49#8, 0x0d#8, 0x00#8, 0xb4#8, 0xe8#8, 0xd3#8, 0x42#8, 0xf9#8, 0x1f#8, 0x01#8, 0x15#8, 0xeb#8,
      0xea#8, 0x33#8, 0x95#8, 0x9a#8, 0x08#8, 0x01#8, 0x0a#8, 0xcb#8, 0xaa#8, 0x02#8, 0x08#8, 0xcb#8, 0x33#8, 0x01#8, 0x0a#8, 0xeb#8, 0x09#8, 0x1d#8, 0x00#8, 0x54#8,
      0xe9#8, 0x03#8, 0x15#8, 0xaa#8, 0xe8#8, 0x00#8, 0x00#8, 0x14#8],
    relocs := [] }

private theorem ringSub0d9cAtom_ok :
    checkSubCodeAtom spqrSendCoinsAtom ringSub0d9cAtom 0x0d9c = true := by decide

/-! ## 2. Shared Ring-Buffer & `Chain` Deallocation Tail (`0x11b0..0x11e4`) -/

private theorem cleanup_11dc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m m.freeStackNeed)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack pa sa : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (stOut : States spqrPolyApi (spqrAuthApi F))
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64) (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hsimd : SimdCalleeSaved rb0 rb)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hstates_sn : 64 + m.freeStackNeed ≤ calleeStack)
    (hdrop_exit : ∀ rbExit : MachineRegs,
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x11fc#64)
        (ctx ∗ SendDropExitAt11fc pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rbExit)
        (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x11dc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x30 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        ChainSlotAt0x60 m.Block sp rb.x23 ∗ ptsToUninit (sp + 0xb0#64) 0xe0 ∗
        StatesOwn m.Block (sp + 0x190#64) .full stOut ∗ ptsToUninit (sp + 0x530#64) (0x1f20 - 0x530) ∗
        SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
        SendResultOwn m.Block sretPtr .full (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape) (spqrSendTapeAfter F K stateBs tape) ∗
        m.Heap pa sa)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  dsimp only; set sp := rb0.sp - 0x1f80#64
  have hcode := ctx_spqr_send_code hctx; have hven11e0 := hpl.no_veneers spqrSendCoinsAtom.id 0x11e0
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hrb_sp : regsOwn rb = regsOwn { rb with sp := sp } := by
    congr 1; cases rb; dsimp only at hsp_eq ⊢; subst hsp_eq; rfl
  rw [hrb_sp]; sym_steps to 0x11e0
  sym_call (drop_states_fixed_ok m (sp + 0x190#64) stOut pa sa m.freeStackNeed hpl hctx hdealloc)
  refine reaches_merge_uninit (sp + 0xb0#64) 0xe0 0x3a0 (by decide)
    (by rw [show (sp + 0xb0#64) + 0xe0#64 = sp + 0x190#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0xb0#64) 0x480 (0x1f20 - 0x530) (by decide)
    (by rw [show 0xe0 + 0x3a0 = 0x480 from rfl,
            show (sp + 0xb0#64) + 0x480#64 = sp + 0x530#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rbF
  have hcs : Carbon.CalleeSavedPreserved _ _ := ‹_›
  have hsimd1 := simdCalleeSaved_step hsimd hcs
  have hx23 : rbF.x23 = rb.x23 := by dsimp [rbF]
  rw [← hx23]
  refine Reaches.mono_pre ?_
    (cleanup_11e4_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape
      physAvail slotsAvail physNeed slotsNeed calleeStack pa sa rb0 rbF stPb
      (by dsimp [rbF]) hsp0_al hsp0_bnd
      (by dsimp [rbF]; exact hsimd1) hpa hsa (by omega) hdrop_exit)
  rw [show 0x480 + (0x1f20 - 0x530) = 0x1f20 - 0xb0 from rfl]
  sep_perm

private theorem cleanup_11c8_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m m.freeStackNeed)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac) (stateBs tape nextRoot : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack pa sa : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (stOut : States spqrPolyApi (spqrAuthApi F))
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64) (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hsimd : SimdCalleeSaved rb0 rb)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) (hstates_sn : 64 + m.freeStackNeed ≤ calleeStack)
    (hdrop_exit : ∀ rbExit : MachineRegs,
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x11fc#64)
        (ctx ∗ SendDropExitAt11fc pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rbExit)
        (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x11c8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x30 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        ChainSlotAt0x60 m.Block sp rb.x23 ∗ ptsToUninit (sp + 0xb0#64) 0xe0 ∗
        StatesOwn m.Block (sp + 0x190#64) .full stOut ∗ ptsToUninit (sp + 0x530#64) 0x80 ∗
        SpqrByteVecOwn m.Block (sp + 0x5b0#64) .full nextRoot ∗ ptsToUninit (sp + 0x5c8#64) (0x1f20 - 0x5c8) ∗
        SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
        SendResultOwn m.Block sretPtr .full (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape) (spqrSendTapeAfter F K stateBs tape) ∗
        m.Heap pa sa)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  dsimp only; set sp := rb0.sp - 0x1f80#64
  have hcode := ctx_spqr_send_code hctx; have hven11d8 := hpl.no_veneers spqrSendCoinsAtom.id 0x11d8
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hfree_sn : m.freeStackNeed ≤ calleeStack := by omega
  have hrb_sp : regsOwn rb = regsOwn { rb with sp := sp } := by
    congr 1; cases rb; dsimp only at hsp_eq ⊢; subst hsp_eq; rfl
  rw [hrb_sp]
  refine reaches_open_byteVec (sp + 0x5b0#64) nextRoot (by sep_frame; exact Entails.rfl) ?_
  intro nrCap nrPtr hnrLe hnrLt63 hnrNe _
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x11cc; sym_branch hcbz
  · by_cases hcap0 : nrCap = 0
    · subst hcap0; simp only [↓reduceIte, Carbon.emp_sepConj]
      refine reaches_forget_vecHdr24 (sp + 0x5b0#64) 0#64 nrPtr (BitVec.ofNat 64 nextRoot.length) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (sp + 0x530#64) 0x80 24 (by decide)
        (by rw [show (sp + 0x530#64) + 0x80#64 = sp + 0x5b0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (sp + 0x530#64) 0x98 (0x1f20 - 0x5c8) (by decide)
        (by rw [show 0x80 + 24 = 0x98 from rfl, show (sp + 0x530#64) + 0x98#64 = sp + 0x5c8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbF; have hx23F : rbF.x23 = rb.x23 := rfl
      rw [← hx23F]
      refine Reaches.mono_pre ?_
        (cleanup_11dc_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape
          physAvail slotsAvail physNeed slotsNeed calleeStack pa sa rb0 rbF stPb stOut
          (by dsimp [rbF]) hsp0_al hsp0_bnd (by dsimp [rbF]; exact hsimd) hpa hsa hstates_sn hdrop_exit)
      rw [show 0x98 + (0x1f20 - 0x5c8) = 0x1f20 - 0x530 from rfl]; sep_perm
    · exact absurd ((cap_ofNat64_eq_zero_iff hnrLt63).mp (by simpa using hcbz)) hcap0
  · by_cases hcap0 : nrCap = 0
    · subst hcap0; simp at hcbz
    · simp only [hcap0, ↓reduceIte]
      refine reaches_bupd_at
        (ptsTo nrPtr .full nextRoot ∗
          (ptsToUninit (nrPtr + BitVec.ofNat 64 nextRoot.length) (nrCap - nextRoot.length) ∗
           m.Block nrPtr nrCap))
        (ptsToUninit nrPtr nrCap ∗ m.Block nrPtr nrCap)
        (by sep_frame; exact Entails.rfl) (reclaim_byteVec_buf m hnrLe hnrLt63) ?_
      rw [show (sp + 0x5b0#64) + 8#64 = sp + 0x5b8#64 by bv_omega]
      refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x11d8
      sym_call (dealloc_no_refund_ok m nrPtr nrCap pa sa m.freeStackNeed hdealloc)
      refine reaches_forget_vecHdr24 (sp + 0x5b0#64) (BitVec.ofNat 64 nrCap) nrPtr
        (BitVec.ofNat 64 nextRoot.length)
        (by rw [show (sp + 0x5b0#64) + 8#64 = sp + 0x5b8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (sp + 0x530#64) 0x80 24 (by decide)
        (by rw [show (sp + 0x530#64) + 0x80#64 = sp + 0x5b0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (sp + 0x530#64) 0x98 (0x1f20 - 0x5c8) (by decide)
        (by rw [show 0x80 + 24 = 0x98 from rfl, show (sp + 0x530#64) + 0x98#64 = sp + 0x5c8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbF; have hcs : Carbon.CalleeSavedPreserved _ _ := ‹_›
      have hsimd1 := simdCalleeSaved_step hsimd hcs; have hx23 : rbF.x23 = rb.x23 := by dsimp [rbF]
      rw [← hx23]
      refine Reaches.mono_pre ?_
        (cleanup_11dc_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape
          physAvail slotsAvail physNeed slotsNeed calleeStack pa sa rb0 rbF stPb stOut
          (by dsimp [rbF]) hsp0_al hsp0_bnd (by dsimp [rbF]; exact hsimd1) hpa hsa hstates_sn hdrop_exit)
      rw [show 0x98 + (0x1f20 - 0x5c8) = 0x1f20 - 0x530 from rfl]; sep_perm

private theorem cleanup_11b0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m m.freeStackNeed)
    (sretPtr stateHdrPtr nextPtr bufPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape nextRoot : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack pa sa cap : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (stOut : States spqrPolyApi (spqrAuthApi F))
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsimd : SimdCalleeSaved rb0 rb)
    (hx20 : rb.x20 = bufPtr) (hx21 : rb.x21 = BitVec.ofNat 64 cap)
    (hcap112 : cap * 112 < 2 ^ 63) (hbuf_ne : bufPtr ≠ 0#64)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hstates_sn : 64 + m.freeStackNeed ≤ calleeStack)
    (hdrop_exit : ∀ rbExit : MachineRegs,
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x11fc#64)
        (ctx ∗ SendDropExitAt11fc pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rbExit)
        (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x11b0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
        (if cap = 0 then emp else ptsToUninit bufPtr (cap * 112) ∗ m.Block bufPtr (cap * 112)) ∗
        ptsToUninit sp 0x30 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        ChainSlotAt0x60 m.Block sp rb.x23 ∗
        ptsToUninit (sp + 0xb0#64) 0xe0 ∗
        StatesOwn m.Block (sp + 0x190#64) .full stOut ∗
        ptsToUninit (sp + 0x530#64) 0x80 ∗
        SpqrByteVecOwn m.Block (sp + 0x5b0#64) .full nextRoot ∗
        ptsToUninit (sp + 0x5c8#64) (0x1f20 - 0x5c8) ∗
        SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
        SendResultOwn m.Block sretPtr .full
          (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
          (spqrSendTapeAfter F K stateBs tape) ∗
        m.Heap pa sa)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  dsimp only
  set sp := rb0.sp - 0x1f80#64
  have hcode := ctx_spqr_send_code hctx
  have hven11c4 := hpl.no_veneers spqrSendCoinsAtom.id 0x11c4
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hfree_sn : m.freeStackNeed ≤ calleeStack := by omega
  have hcap63 : cap < 2 ^ 63 := by omega
  have hrb : regsOwn rb = regsOwn { rb with sp := sp, x20 := bufPtr, x21 := BitVec.ofNat 64 cap } := by
    congr 1; cases rb; dsimp only at hsp_eq hx20 hx21 ⊢; subst hsp_eq hx20 hx21; rfl
  rw [hrb]
  sym_branch hcbz
  · by_cases hcap0 : cap = 0
    · subst hcap0; simp only [↓reduceIte, Carbon.emp_sepConj]; sym_bind_regs rbF
      have hx23F : rbF.x23 = rb.x23 := rfl
      rw [← hx23F]
      refine Reaches.mono_pre ?_
        (cleanup_11c8_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape nextRoot physAvail slotsAvail physNeed slotsNeed calleeStack pa sa
          rb0 rbF stPb stOut (by dsimp [rbF]) hsp0_al hsp0_bnd (by dsimp [rbF]; exact hsimd)
          hpa hsa hstates_sn hdrop_exit)
      sep_perm
    · exact absurd ((cap_ofNat64_eq_zero_iff hcap63).mp (by simpa using hcbz)) hcap0
  · by_cases hcap0 : cap = 0
    · subst hcap0; simp at hcbz
    · simp only [hcap0, ↓reduceIte]; sym_steps to 0x11c4
      simp only [show (BitVec.ofNat 64 cap <<< 7) - (BitVec.ofNat 64 cap <<< 4) = BitVec.ofNat 64 (cap * 112) by bv_omega]
      sym_call (dealloc_no_refund_ok m bufPtr (cap * 112) pa sa m.freeStackNeed hdealloc)
      sym_bind_regs rbF; have hcs : Carbon.CalleeSavedPreserved _ _ := ‹_›
      have hsimd1 := simdCalleeSaved_step hsimd hcs; have hx23 : rbF.x23 = rb.x23 := rfl
      rw [← hx23]
      refine Reaches.mono_pre ?_
        (cleanup_11c8_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape nextRoot physAvail slotsAvail physNeed slotsNeed calleeStack pa sa
          rb0 rbF stPb stOut (by dsimp [rbF]) hsp0_al hsp0_bnd (by dsimp [rbF]; exact hsimd1) hpa hsa hstates_sn hdrop_exit)
      sep_perm

private theorem reaches_forget_vd_hdr32 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (sp w0 w1 w2 w3 : BitVec 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToUninit (sp + 0x530#64) 0x60 ∗
      ptsToU64 (sp + 0x590#64) .full w0 ∗ ptsToU64 (sp + 0x598#64) .full w1 ∗
      ptsToU64 (sp + 0x5a0#64) .full w2 ∗ ptsToU64 (sp + 0x5a8#64) .full w3) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (sp + 0x530#64) 0x80 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_u64 (sp + 0x590#64) w0 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (sp + 0x598#64) w1 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (sp + 0x5a0#64) w2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (sp + 0x5a8#64) w3 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x530#64) 0x60 8 (by decide)
    (by rw [show (sp + 0x530#64) + 0x60#64 = sp + 0x590#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x530#64) 0x68 8 (by decide)
    (by rw [show (sp + 0x530#64) + 0x68#64 = sp + 0x598#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x530#64) 0x70 8 (by decide)
    (by rw [show (sp + 0x530#64) + 0x70#64 = sp + 0x5a0#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x530#64) 0x78 8 (by decide)
    (by rw [show (sp + 0x530#64) + 0x78#64 = sp + 0x5a8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  exact hk

/-! ## 3. Full `Chain::send_key` Error Cleanup (`0x0d9c..0x11e0`) -/

set_option maxHeartbeats 400000 in
private theorem cleanup_ring_from_0dcc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m m.freeStackNeed)
    (sretPtr stateHdrPtr nextPtr bufPtr : BitVec 64) (dqState dqTape : Dfrac) (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack pa sa cap head : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (stOut : States spqrPolyApi (spqrAuthApi F)) (ch' : Chain)
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64) (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hsimd : SimdCalleeSaved rb0 rb)
    (hx9 : rb.x9 = BitVec.ofNat 64 ch'.links.length) (hx21 : rb.x21 = BitVec.ofNat 64 cap)
    (hlen_le : ch'.links.length ≤ cap) (hcap112_lt : cap * 112 < 2 ^ 63)
    (hcap_pos_head : 0 < cap → head < cap) (hbuf_ne : bufPtr ≠ 0#64)
    (hbuf_al : bufPtr.toNat % 8 = 0) (hbuf_bnd : bufPtr.toNat + cap * 112 ≤ 2 ^ 64)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hstates_sn : 64 + m.freeStackNeed ≤ calleeStack)
    (hdrop_exit : ∀ rbExit : MachineRegs,
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x11fc#64)
        (ctx ∗ SendDropExitAt11fc pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rbExit)
        (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0dcc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x30 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        ChainSlotAt0x60 m.Block sp rb.x23 ∗ ptsToUninit (sp + 0xb0#64) 0xe0 ∗
        StatesOwn m.Block (sp + 0x190#64) .full stOut ∗ ptsToUninit (sp + 0x530#64) 0x60 ∗
        ptsToU64 (sp + 0x590#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (sp + 0x598#64) .full bufPtr ∗
        ptsToU64 (sp + 0x5a0#64) .full (BitVec.ofNat 64 head) ∗
        ptsToU64 (sp + 0x5a8#64) .full (BitVec.ofNat 64 ch'.links.length) ∗
        (if cap = 0 then emp
         else if head + ch'.links.length ≤ cap then
           ChainEpochSliceOwn m.Block (bufPtr + BitVec.ofNat 64 (head * 112)) .full ch'.links ∗
             ptsToUninit bufPtr (head * 112) ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + ch'.links.length) * 112))
               ((cap - (head + ch'.links.length)) * 112) ∗ m.Block bufPtr (cap * 112)
         else
           let firstLen := cap - head; let wrapLen := ch'.links.length - firstLen
           ChainEpochSliceOwn m.Block (bufPtr + BitVec.ofNat 64 (head * 112)) .full (ch'.links.take firstLen) ∗
             ChainEpochSliceOwn m.Block bufPtr .full (ch'.links.drop firstLen) ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗
             m.Block bufPtr (cap * 112)) ∗
        SpqrByteVecOwn m.Block (sp + 0x5b0#64) .full ch'.nextRoot ∗
        ptsToUninit (sp + 0x5c8#64) (0x1f20 - 0x5c8) ∗ SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
        SendResultOwn m.Block sretPtr .full (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape) (spqrSendTapeAfter F K stateBs tape) ∗
        m.Heap pa sa)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  dsimp only; set sp := rb0.sp - 0x1f80#64
  have hcode := ctx_spqr_send_code hctx
  have hven19c := shiftAtomPl_no_veneers (parentId := spqrSendCoinsAtom.id)
    (subId := encSub1004Atom.id) (startOff := 0x1004) hpl.no_veneers encSub1004Atom.id 0x19c
  have hven1a8 := shiftAtomPl_no_veneers (parentId := spqrSendCoinsAtom.id)
    (subId := encSub1004Atom.id) (startOff := 0x1004) hpl.no_veneers encSub1004Atom.id 0x1a8
  let plEnc := shiftAtomPl pl spqrSendCoinsAtom.id encSub1004Atom.id 0x1004
  let plRing := shiftAtomPl pl spqrSendCoinsAtom.id ringSub0d9cAtom.id 0x0d9c
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hslice_sn : 32 + m.freeStackNeed ≤ calleeStack := by omega
  have hcap63 : cap < 2 ^ 63 := by omega
  have hlen63 : ch'.links.length < 2 ^ 63 := by omega
  have hrb : regsOwn rb = regsOwn { rb with sp := sp, x9 := BitVec.ofNat 64 ch'.links.length, x21 := BitVec.ofNat 64 cap } := by
    congr 1; cases rb; dsimp only at hsp_eq hx9 hx21 ⊢; subst hsp_eq hx9 hx21; rfl
  rw [hrb]
  refine reaches_with_subAtom ringSub0d9cAtom 0x0d9c 0x30 hcode ringSub0d9cAtom_ok rfl fun _ => ?_
  sym_branch hlen_cbz
  · refine reaches_exit_sub ringSub0d9cAtom 0x0d9c ctx 0x0f74#64
      (by generalize CodeAtomLoaded ringSub0d9cAtom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
      (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
    have hlen0 : ch'.links.length = 0 := (cap_ofNat64_eq_zero_iff hlen63).mp (by simpa using hlen_cbz)
    rw [List.eq_nil_of_length_eq_zero hlen0]; dsimp only [List.length_nil]
    sym_steps to 0x1190
    refine reaches_with_subAtom encSub1004Atom 0x1004 0x18c hcode encSub1004Atom_ok rfl fun _ => ?_
    sym_steps to 0x19c
    sym_call (liftAtomOk encSub1004Atom 0x1004 (drop_slice_chain_epoch_empty_ok m bufPtr pa sa m.freeStackNeed hpl hctx hdealloc))
    have hcsA : Carbon.CalleeSavedPreserved _ _ := ‹_›; sym_bind_regs rA
    rw [regsOwn_set_sp_x19_x20 rA sp 0#64 bufPtr rfl rfl rfl]
    refine reaches_to_subCtx (CodeAtomLoaded encSub1004Atom plEnc) ctx
      (by generalize CodeAtomLoaded encSub1004Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x1a8
    sym_call (liftAtomOk encSub1004Atom 0x1004 (drop_slice_chain_epoch_empty_ok m bufPtr pa sa m.freeStackNeed hpl hctx hdealloc))
    refine reaches_exit_sub encSub1004Atom 0x1004 ctx 0x11b0#64
      (by dsimp only [plEnc]; generalize CodeAtomLoaded encSub1004Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
      (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
    refine reaches_forget_vd_hdr32 sp (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 head) 0#64 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
    by_cases hcap0 : cap = 0
    · subst hcap0; simp only [↓reduceIte]; sym_bind_regs rbF; have hcsB : Carbon.CalleeSavedPreserved _ _ := ‹_›
      have hsimd1 := simdCalleeSaved_step (simdCalleeSaved_step hsimd hcsA) hcsB
      have hx23F : rbF.x23 = rb.x23 := rfl
      refine Reaches.mono_pre ?_
        (cleanup_11b0_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr bufPtr dqState dqTape
          stateBs tape ch'.nextRoot physAvail slotsAvail physNeed slotsNeed calleeStack pa sa 0
          rb0 rbF stPb stOut rfl hsp0_al hsp0_bnd (by dsimp [rbF]; exact hsimd1) rfl rfl
          (by decide) hbuf_ne hpa hsa hstates_sn hdrop_exit)
      dsimp only [sp]; rw [hx23F]; simp only [↓reduceIte]; sep_perm
    · have hhead_lt : head < cap := hcap_pos_head (by omega)
      have hnw : head ≤ cap := by omega
      simp only [hcap0, hnw, ↓reduceIte, ChainEpochSliceOwn, Carbon.emp_sepConj, Nat.add_zero]
      refine reaches_merge_uninit bufPtr (head * 112) ((cap - head) * 112) (by omega) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbF; have hcsB : Carbon.CalleeSavedPreserved _ _ := ‹_›
      have hsimd1 := simdCalleeSaved_step (simdCalleeSaved_step hsimd hcsA) hcsB
      have hx23F : rbF.x23 = rb.x23 := rfl
      refine Reaches.mono_pre ?_
        (cleanup_11b0_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr bufPtr dqState dqTape
          stateBs tape ch'.nextRoot physAvail slotsAvail physNeed slotsNeed calleeStack pa sa cap
          rb0 rbF stPb stOut rfl hsp0_al hsp0_bnd (by dsimp [rbF]; exact hsimd1) rfl rfl
          hcap112_lt hbuf_ne hpa hsa hstates_sn hdrop_exit)
      dsimp only [sp]; rw [hx23F, show head * 112 + (cap - head) * 112 = cap * 112 by rw [← Nat.add_mul, Nat.add_sub_of_le hnw]]
      simp only [hcap0, ↓reduceIte]; sep_perm
  · have hlen_pos : 0 < ch'.links.length := by
      by_contra h0; rw [show ch'.links.length = 0 by omega] at hlen_cbz; simp at hlen_cbz
    have hcap_ne : cap ≠ 0 := by omega
    have hhead_lt : head < cap := hcap_pos_head (by omega)
    sym_steps to 0x4c
    have hcsel_cond : decide (BitVec.ofNat 64 head < BitVec.ofNat 64 cap) = true :=
      bv_lt_of_nat_lt hhead_lt (by omega)
    simp only [hcsel_cond, ↓reduceIte, BitVec.sub_zero,
      show BitVec.ofNat 64 cap - BitVec.ofNat 64 head = BitVec.ofNat 64 (cap - head) by bv_omega]
    sym_branch hbls
    · refine reaches_exit_sub ringSub0d9cAtom 0x0d9c ctx 0x1188#64
        (by generalize CodeAtomLoaded ringSub0d9cAtom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
        (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
      have hle_fc : ch'.links.length ≤ cap - head :=
        (bv_le_iff_nat_le (by omega) (by omega)).mp (by simpa using hbls)
      have hnw : head + ch'.links.length ≤ cap := by omega
      simp only [hcap_ne, hnw, ↓reduceIte]
      refine reaches_with_subAtom encSub1004Atom 0x1004 0x184 hcode encSub1004Atom_ok rfl fun _ => ?_
      sym_steps to 0x19c
      simp only [show bufPtr + BitVec.ofNat 64 head * BitVec.zeroExtend 64 (BitVec.truncate 32 112#64) =
          bufPtr + BitVec.ofNat 64 (head * 112) by change bufPtr + BitVec.ofNat 64 head * 112#64 = _; rw [← BitVec.ofNat_mul],
        show (BitVec.ofNat 64 head + BitVec.ofNat 64 ch'.links.length) - BitVec.ofNat 64 head = BitVec.ofNat 64 ch'.links.length by bv_omega]
      sym_call (liftAtomOk encSub1004Atom 0x1004 (drop_slice_chain_epoch_fixed_ok m (bufPtr + BitVec.ofNat 64 (head * 112)) ch'.links pa sa m.freeStackNeed hpl hctx hdealloc))
      have hcsA : Carbon.CalleeSavedPreserved _ _ := ‹_›; sym_bind_regs rA
      rw [regsOwn_set_sp_x19_x20 rA sp 0#64 bufPtr rfl rfl rfl]
      refine reaches_to_subCtx (CodeAtomLoaded encSub1004Atom plEnc) ctx
        (by generalize CodeAtomLoaded encSub1004Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x1a8
      sym_call (liftAtomOk encSub1004Atom 0x1004 (drop_slice_chain_epoch_empty_ok m bufPtr pa sa m.freeStackNeed hpl hctx hdealloc))
      refine reaches_exit_sub encSub1004Atom 0x1004 ctx 0x11b0#64
        (by generalize CodeAtomLoaded encSub1004Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
        (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
      refine reaches_merge_uninit bufPtr (head * 112) (ch'.links.length * 112) (by omega) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit bufPtr ((head + ch'.links.length) * 112) ((cap - (head + ch'.links.length)) * 112) (by omega)
        (by rw [show head * 112 + ch'.links.length * 112 = (head + ch'.links.length) * 112 by rw [Nat.add_mul]]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_vd_hdr32 sp (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 head) (BitVec.ofNat 64 ch'.links.length) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbF; have hcsB : Carbon.CalleeSavedPreserved _ _ := ‹_›
      have hsimd1 := simdCalleeSaved_step (simdCalleeSaved_step hsimd hcsA) hcsB
      have hx23F : rbF.x23 = rb.x23 := rfl
      refine Reaches.mono_pre ?_
        (cleanup_11b0_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr bufPtr dqState dqTape
          stateBs tape ch'.nextRoot physAvail slotsAvail physNeed slotsNeed calleeStack pa sa cap
          rb0 rbF stPb stOut rfl hsp0_al hsp0_bnd (by dsimp [rbF]; exact hsimd1) rfl rfl
          hcap112_lt hbuf_ne hpa hsa hstates_sn hdrop_exit)
      dsimp only [sp]; rw [hx23F, show (head + ch'.links.length) * 112 + (cap - (head + ch'.links.length)) * 112 = cap * 112 by rw [← Nat.add_mul, Nat.add_sub_of_le hnw]]
      simp only [hcap_ne, ↓reduceIte]; sep_perm
    · have hgt_fc : cap - head < ch'.links.length := by
        have hnot : ¬ (ch'.links.length ≤ cap - head) :=
          mt (bv_le_iff_nat_le (by omega) (by omega)).mpr (by simpa using hbls)
        omega
      have hnw : ¬ (head + ch'.links.length ≤ cap) := by omega
      simp only [hcap_ne, hnw, ↓reduceIte]
      let firstLen := cap - head; let wrapLen := ch'.links.length - firstLen
      have hwrap_le_head : wrapLen ≤ head := by omega
      sym_steps to 0x3f4
      refine reaches_exit_sub ringSub0d9cAtom 0x0d9c ctx 0x1190#64
        (by generalize CodeAtomLoaded ringSub0d9cAtom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
        (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
      refine reaches_with_subAtom encSub1004Atom 0x1004 0x18c hcode encSub1004Atom_ok rfl fun _ => ?_
      sym_steps to 0x19c
      have hx0_eq : bufPtr + BitVec.ofNat 64 head * BitVec.zeroExtend 64 (BitVec.truncate 32 112#64) =
          bufPtr + BitVec.ofNat 64 (head * 112) := by
        change bufPtr + BitVec.ofNat 64 head * 112#64 = _; rw [← BitVec.ofNat_mul]
      have htake_len : (ch'.links.take firstLen).length = firstLen := by simp [firstLen]; omega
      have hx1_eq : BitVec.ofNat 64 cap - BitVec.ofNat 64 head = BitVec.ofNat 64 (ch'.links.take firstLen).length := by
        rw [htake_len]; dsimp [firstLen]; bv_omega
      have hx19_eq : BitVec.ofNat 64 ch'.links.length - BitVec.ofNat 64 (cap - head) =
          BitVec.ofNat 64 (ch'.links.drop firstLen).length := by rw [List.length_drop]; dsimp [firstLen]; bv_omega
      simp only [hx0_eq, hx1_eq, hx19_eq]
      sym_call (liftAtomOk encSub1004Atom 0x1004 (drop_slice_chain_epoch_fixed_ok m (bufPtr + BitVec.ofNat 64 (head * 112)) (ch'.links.take firstLen) pa sa m.freeStackNeed hpl hctx hdealloc))
      have hcsA : Carbon.CalleeSavedPreserved _ _ := ‹_›; sym_bind_regs rA
      rw [regsOwn_set_sp_x19_x20 rA sp (BitVec.ofNat 64 (ch'.links.drop firstLen).length) bufPtr rfl rfl rfl]
      refine reaches_to_subCtx (CodeAtomLoaded encSub1004Atom plEnc) ctx
        (by generalize CodeAtomLoaded encSub1004Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x1a8
      sym_call (liftAtomOk encSub1004Atom 0x1004 (drop_slice_chain_epoch_fixed_ok m bufPtr (ch'.links.drop firstLen) pa sa m.freeStackNeed hpl hctx hdealloc))
      refine reaches_exit_sub encSub1004Atom 0x1004 ctx 0x11b0#64
        (by dsimp only [plEnc]; generalize CodeAtomLoaded encSub1004Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
        (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
      rw [htake_len, List.length_drop]
      refine reaches_merge_uninit bufPtr (wrapLen * 112) ((head - wrapLen) * 112) (by omega) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit bufPtr (head * 112) (firstLen * 112) (by omega)
        (by rw [show wrapLen * 112 + (head - wrapLen) * 112 = head * 112 by rw [← Nat.add_mul, Nat.add_sub_of_le hwrap_le_head]]
            sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_vd_hdr32 sp (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 head)
        (BitVec.ofNat 64 ch'.links.length) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbF; have hcsB : Carbon.CalleeSavedPreserved _ _ := ‹_›
      have hsimd1 := simdCalleeSaved_step (simdCalleeSaved_step hsimd hcsA) hcsB
      have hx23F : rbF.x23 = rb.x23 := rfl
      refine Reaches.mono_pre ?_
        (cleanup_11b0_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr bufPtr dqState dqTape
          stateBs tape ch'.nextRoot physAvail slotsAvail physNeed slotsNeed calleeStack pa sa cap
          rb0 rbF stPb stOut rfl hsp0_al hsp0_bnd (by dsimp [rbF]; exact hsimd1) rfl rfl
          hcap112_lt hbuf_ne hpa hsa hstates_sn hdrop_exit)
      dsimp only [sp]; rw [hx23F, show head * 112 + firstLen * 112 = cap * 112 by dsimp [firstLen]; rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]]
      simp only [hcap_ne, ↓reduceIte]; sep_perm

set_option maxHeartbeats 400000 in
/-- Executes `0x0d9c..0x0df0`, `0x0f74..0x0f7c`, and `0x1188..0x11e0` on `Chain::send_key` error:
packs `SendResultOwn ... (.error (.err err))`, drops both `VecDeque<ChainEpoch>` ring-buffer slices,
deallocates the ring buffer and `ch'.nextRoot`, drops `stOut`, and closes via `cleanup_11e4_ok`. -/
theorem cleanup_send_key_err_0d9c_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m m.freeStackNeed)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack pa sa : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState)
    (stOut : States spqrPolyApi (spqrAuthApi F)) (ch' : Chain) (err : Error)
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsimd : SimdCalleeSaved rb0 rb)
    (hx19 : rb.x19 = sretPtr)
    (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (hres_eq : (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 =
      .error (.err err))
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hstates_sn : 64 + m.freeStackNeed ≤ calleeStack)
    (hdrop_exit : ∀ rbExit : MachineRegs,
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x11fc#64)
        (ctx ∗ SendDropExitAt11fc pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rbExit)
        (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0d9c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗ ptsToUninit sretPtr 0x48 ∗
        ptsToUninit sp 0x30 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        ChainSlotAt0x60 m.Block sp rb.x23 ∗ ptsToUninit (sp + 0xb0#64) 0xe0 ∗
        StatesOwn m.Block (sp + 0x190#64) .full stOut ∗ ptsToUninit (sp + 0x530#64) 0x60 ∗
        ChainOwn m.Block (sp + 0x590#64) .full ch' ∗ ptsToUninit (sp + 0x5e8#64) (0x1260 - 0x5e8) ∗
        SendKeyResultOwn m.Block (sp + 0x1260#64) .full (.error err) ∗
        ptsToUninit (sp + 0x1288#64) (0x1f20 - 0x1288) ∗ SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
          (spqrSendTapeAfter F K stateBs tape) ∗ m.Heap pa sa)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  dsimp only; set sp := rb0.sp - 0x1f80#64
  have hcode := ctx_spqr_send_code hctx
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hrb : regsOwn rb = regsOwn { rb with sp := sp, x19 := sretPtr } := by
    congr 1; cases rb; dsimp only at hsp_eq hx19 ⊢; subst hsp_eq hx19; rfl
  rw [hrb]; unfold SendKeyResultOwn; dsimp only; sym_open_inv as ⟨skTail8⟩
  refine reaches_entails_at (SpqrErrorOwn ((sp + 0x1260#64) + 8#64) .full err) _
    (by sep_frame; exact Entails.rfl) (spqrErrorOwn_to_raw24 ((sp + 0x1260#64) + 8#64) err) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun errBs => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun herr24 => ?_
  rw [show (sp + 0x1260#64) + 8#64 = sp + 0x1268#64 by bv_omega, show (sp + 0x1260#64) + 0x20#64 = sp + 0x1280#64 by bv_omega,
      split_24_4_4_8_8 (sp + 0x1268#64) herr24, show (sp + 0x1268#64) + 4#64 = sp + 0x126c#64 by bv_omega,
      show (sp + 0x1268#64) + 8#64 = sp + 0x1270#64 by bv_omega, show (sp + 0x1268#64) + 16#64 = sp + 0x1278#64 by bv_omega]
  refine reaches_pull (ptsToUninit sretPtr 0x48) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.materialize_uninit sretPtr 0x48 fun sretInit hsret72 => ?_
  rw [split_sret72_stp sretPtr hsret72]; unfold ChainOwn; sym_open_inv as ⟨chPad4⟩
  generalize he0 : errBs.take 4 = e0; generalize he1 : (errBs.drop 4).take 4 = e1
  generalize he2 : (errBs.drop 8).take 8 = e2; generalize he3 : errBs.drop 16 = e3
  generalize hs3 : sretInit.drop 32 = s3
  have he0_len : e0.length = 4 := by subst he0; simp [herr24]
  have he1_len : e1.length = 4 := by subst he1; simp [herr24]
  have he2_len : e2.length = 8 := by subst he2; simp [herr24]
  have he3_len : e3.length = 8 := by subst he3; simp [herr24]
  have hs0_len : (sretInit.take 8).length = 8 := by simp [hsret72]
  have hs1_len : ((sretInit.drop 8).take 8).length = 8 := by simp [hsret72]
  have hs2_len : ((sretInit.drop 16).take 16).length = 16 := by simp [hsret72]
  have hs3_len : s3.length = 40 := by subst hs3; simp [hsret72]
  refine reaches_pull (VecDequeChainEpochOwn m.Block (sp + 0x590#64) .full ch'.links) (by sep_frame; exact Entails.rfl) ?_
  unfold VecDequeChainEpochOwn
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun head => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bufPtr => ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨hvd_bnd, hlen_le, hcap112, hcap0_head, hcap_pos_head, hbuf_ne, hbuf_al, hbuf_bnd⟩ => ?_
  rw [show (sp + 0x590#64) + 8#64 = sp + 0x598#64 by bv_omega, show (sp + 0x590#64) + 0x10#64 = sp + 0x5a0#64 by bv_omega,
      show (sp + 0x590#64) + 0x18#64 = sp + 0x5a8#64 by bv_omega, show (sp + 0x590#64) + 0x20#64 = sp + 0x5b0#64 by bv_omega,
      show (sp + 0x590#64) + 0x38#64 = sp + 0x5c8#64 by bv_omega, show (sp + 0x590#64) + 0x40#64 = sp + 0x5d0#64 by bv_omega,
      show (sp + 0x590#64) + 0x48#64 = sp + 0x5d8#64 by bv_omega, show (sp + 0x590#64) + 0x4c#64 = sp + 0x5dc#64 by bv_omega,
      show (sp + 0x590#64) + 0x50#64 = sp + 0x5e0#64 by bv_omega, show (sp + 0x590#64) + 0x54#64 = sp + 0x5e4#64 by bv_omega]
  refine reaches_forget_u64 (sp + 0x5c8#64) ch'.currentEpoch (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (sp + 0x5d0#64) ch'.sendEpoch (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x5d8#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x5dc#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x5e0#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (sp + 0x5e4#64) 4 (by sep_frame; exact Entails.rfl) ‹_› ?_
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  refine reaches_with_subAtom ringSub0d9cAtom 0x0d9c 0 hcode ringSub0d9cAtom_ok rfl fun _ => ?_
  sym_steps to 0x08; sym_branch _htbz; sym_steps to 0x30
  refine reaches_exit_sub ringSub0d9cAtom 0x0d9c ctx 0x0dcc#64
    (by generalize CodeAtomLoaded ringSub0d9cAtom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
    (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
  sym_bind_regs rbM
  simp only [leBytes32_word32_exact he0_len, leBytes32_word32_exact he1_len,
    leBytes64_word64_exact he2_len, leBytes64_word64_exact he3_len]
  have herr_repack : (ptsTo (sretPtr + 8#64) .full (e0 ++ e1) ∗ ptsTo (sretPtr + 16#64) .full (e2 ++ e3)) =
      ptsTo (sretPtr + 8#64) .full errBs := by
    have ha := ptsTo_append (addr := sretPtr + 8#64) (dq := .full) (bs1 := e0 ++ e1) (bs2 := e2 ++ e3)
      (by simp [he0_len, he1_len, he2_len, he3_len])
    have heq24 : (e0 ++ e1) ++ (e2 ++ e3) = errBs := by
      subst he0 he1 he2 he3
      have hs16 : errBs = errBs.take 16 ++ errBs.drop 16 := (List.take_append_drop 16 _).symm
      have hs8 : errBs.take 16 = errBs.take 8 ++ (errBs.drop 8).take 8 := by
        rw [← List.take_append_drop 8 (errBs.take 16), List.take_take, Nat.min_eq_left (by omega), List.drop_take]
      have hs4 : errBs.take 8 = errBs.take 4 ++ (errBs.drop 4).take 4 := by
        rw [← List.take_append_drop 4 (errBs.take 8), List.take_take, Nat.min_eq_left (by omega), List.drop_take]
      (conv_rhs => rw [hs16, hs8, hs4]); simp only [List.append_assoc]
    rw [heq24, show (e0 ++ e1).length = 8 by simp [he0_len, he1_len],
        show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega] at ha
    exact ha.symm
  have hsret_pack : (ptsTo sretPtr .full (leBytes64 vecNoneNicheWord) ∗
      (ptsTo (sretPtr + 8#64) .full (e0 ++ e1) ∗ ptsTo (sretPtr + 16#64) .full (e2 ++ e3)) ∗
      SpqrErrorRest err errBs ∗ ptsTo (sretPtr + 32#64) .full s3) ⊢
      SendResultOwn m.Block sretPtr .full (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 := by
    rw [herr_repack, hres_eq]; exact sendResultOwn_err_of_raw24 m.Block sretPtr err errBs s3 hsret_bnd hs3_len
  refine reaches_entails_at _ _ (by sep_frame; exact Entails.rfl) hsret_pack ?_
  refine reaches_forget_u64 (sp + 0x1260#64) 1#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x1268#64) 4 (by sep_frame; exact Entails.rfl) he0_len ?_
  refine reaches_forget_ptsTo (sp + 0x126c#64) 4 (by sep_frame; exact Entails.rfl) he1_len ?_
  refine reaches_forget_ptsTo (sp + 0x1270#64) 8 (by sep_frame; exact Entails.rfl) he2_len ?_
  refine reaches_forget_ptsTo (sp + 0x1278#64) 8 (by sep_frame; exact Entails.rfl) he3_len ?_
  refine reaches_forget_ptsTo (sp + 0x1280#64) 8 (by sep_frame; exact Entails.rfl) ‹_› ?_
  have hmerge_5c8 : ptsToUninit (sp + 0x5c8#64) (0x1f20 - 0x5c8) =
      (ptsToUninit (sp + 0x5c8#64) 8 ∗ ptsToUninit (sp + 0x5d0#64) 8 ∗
       ptsToUninit (sp + 0x5d8#64) 4 ∗ ptsToUninit (sp + 0x5dc#64) 4 ∗
       ptsToUninit (sp + 0x5e0#64) 4 ∗ ptsToUninit (sp + 0x5e4#64) 4 ∗
       ptsToUninit (sp + 0x5e8#64) (0x1260 - 0x5e8) ∗ ptsToUninit (sp + 0x1260#64) 8 ∗
       ptsToUninit (sp + 0x1268#64) 4 ∗ ptsToUninit (sp + 0x126c#64) 4 ∗
       ptsToUninit (sp + 0x1270#64) 8 ∗ ptsToUninit (sp + 0x1278#64) 8 ∗
       ptsToUninit (sp + 0x1280#64) 8 ∗ ptsToUninit (sp + 0x1288#64) (0x1f20 - 0x1288)) := by
    rw [show (0x1f20 - 0x5c8 : Nat) = 8 + (8 + (4 + (4 + (4 + (4 + ((0x1260 - 0x5e8) +
          (8 + (4 + (4 + (8 + (8 + (8 + (0x1f20 - 0x1288))))))))))))) from rfl]
    repeat rw [Carbon.ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  have hx23M : rbM.x23 = rb.x23 := rfl
  refine Reaches.mono_pre ?_
    (cleanup_ring_from_0dcc_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr bufPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack pa sa cap head
      rb0 rbM stPb stOut ch' rfl hsp0_al hsp0_bnd (by dsimp [rbM]; exact hsimd) rfl rfl
      hlen_le hcap112 hcap_pos_head hbuf_ne hbuf_al hbuf_bnd hpa hsa hstates_sn hdrop_exit)
  dsimp only [sp]; rw [hx23M, hmerge_5c8]; simp only [↓reduceIte]; sep_perm

end LibsignalBinary.Proofs.Cli.SpqrSendChainRingCleanup
