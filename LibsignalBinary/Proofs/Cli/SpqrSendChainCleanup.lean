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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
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
public import LibsignalBinary.Proofs.Cli.SpqrSendChainPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainLayout -- proof-setup: allow-public-import

/-!
# Error Cleanup Paths (`0x0f0c..0x0f70`, `0x11e4..0x11fc`, `0x1240`) (`Cli.SpqrSendChainCleanup`)

Proves `0-sorry` framing combinators and non-ring-buffer error-exit continuations in
`0x0c00..0x1004` of `spqrSendCoinsAtom` (`0x11e4..0x11fc` `OptVersionNegotiationPB` drop,
`0x0f14..0x0f38` shared `Chain::from_pb` / `chain_from_version_negotiation` error cleanup, and
`0x0f3c..0x0f70` missing chain & negotiation error cleanup) landing on `SendDropExitAt11fc` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendChainCleanup

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs Reaches StackBelow regsOwn emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit pure_sepConj_intro_left sepConj_assoc
  sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_sepConj_left bupd_frame_r)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem Error EpochSecret PqRatchetState States
  spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith send)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (OptChainParamsPBOwn VersionNegotiationPBOwn OptVersionNegotiationPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (StatesOwn SendResultOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad spqrSendTapeAfter)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (spqrSendNextPtrAfter)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (DeallocOk freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok dropGlueFixedSpec_frameX16 dropGlueFixedSpec_frameX30
  reclaim_byteVec_buf reaches_open_byteVec reaches_forget_ptsTo reaches_merge_uninit reaches_forget_u64 reaches_forget_vecHdr24)
open LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf (uninit_of_optChainParamsPb)
open LibsignalBinary.Proofs.Cli.SpqrSendDropStates (drop_states_fixed_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (SimdCalleeSaved simdCalleeSaved_of_call SavedCalleeRegsOwn
  SendExitPost SendEpilogueAt121c SendDropChainAt1204 SendDropExitAt11fc ChainSlotAt0x60)
open LibsignalBinary.Proofs.Cli.SpqrSendChainLayout (ctx_spqr_send_code SpqrErrorRest
  sendResultOwn_err_of_raw24 sendResultOwn_chainNotAvailable OptEsMovedRest split_sret72_q0_u64 split_sret72_u8)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueFixedSpec_frameX16 dropGlueFixedSpec_frameX30

/-! ## 1. `sep_frame`-Friendly `Reaches` Framing & BitVec Guard Helpers -/

theorem reaches_pull {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (A : SepProp) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ A ∗ R) (hk : Reaches onExit pc (A ∗ R) post) : Reaches onExit pc P post :=
  Reaches.mono_pre hperm hk
theorem reaches_to_ctx_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (ctx : SepProp) (r : MachineRegs) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ctx ∗ regsOwn r) ∗ R) (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (Entails.of_eq (sepConj_assoc _ _ _))) hk
theorem reaches_bupd_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (A B : SepProp) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ A ∗ R) (hupd : A ⊢ |==> B) (hk : Reaches onExit pc (B ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm (Entails.trans (sepConj_mono_left _ hupd) (bupd_frame_r B R))) hk
theorem reaches_entails_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (A B : SepProp) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ A ∗ R) (hent : A ⊢ B) (hk : Reaches onExit pc (B ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left _ hent)) hk
attribute [local irreducible] CliSpqrSendLoadedCtx
set_option maxRecDepth 100000
theorem simdCalleeSaved_step {rb0 r1 r2 r3 : MachineRegs}
    (h : SimdCalleeSaved rb0 r1) (hcs : Carbon.CalleeSavedPreserved r2 r3)
    (hv8 : r2.simd.v8 = r1.simd.v8 := by rfl) (hv9 : r2.simd.v9 = r1.simd.v9 := by rfl)
    (hv10 : r2.simd.v10 = r1.simd.v10 := by rfl) (hv11 : r2.simd.v11 = r1.simd.v11 := by rfl)
    (hv12 : r2.simd.v12 = r1.simd.v12 := by rfl) (hv13 : r2.simd.v13 = r1.simd.v13 := by rfl)
    (hv14 : r2.simd.v14 = r1.simd.v14 := by rfl) (hv15 : r2.simd.v15 = r1.simd.v15 := by rfl) :
    SimdCalleeSaved rb0 r3 := by
  refine simdCalleeSaved_of_call ?_ hcs; unfold SimdCalleeSaved at h ⊢
  simp only [hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15]; exact h

private theorem slt_one_zero : (0#64 : BitVec 64).slt 1#64 = true := by decide
private theorem slt_one_ofNat_pos {cap : Nat} (h1 : 1 ≤ cap) (hlt : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap).slt 1#64 = false := by
  unfold BitVec.slt
  have htoInt : (BitVec.ofNat 64 cap).toInt = (cap : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)]
    split <;> omega
  rw [htoInt, show (1#64 : BitVec 64).toInt = 1 from rfl]; simp; omega

/-! ## 2. Shared Tail `0x11e4..0x11fc` (`OptVersionNegotiationPB` Drop -> `SendDropExitAt11fc`) -/

/-- Executes `0x11e4..0x11fc` (deallocating `vn.authKey` when `cap ≥ 1`), folds
`SendDropExitAt11fc`, and closes into `hdrop_exit`. -/
theorem cleanup_11e4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m m.freeStackNeed)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack pa sa : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState)
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64)
    (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsimd : SimdCalleeSaved rb0 rb)
    (hpa : physAvail - physNeed ≤ pa)
    (hsa : slotsAvail - slotsNeed ≤ sa)
    (hfree_sn : m.freeStackNeed ≤ calleeStack)
    (hdrop_exit : ∀ rbExit : MachineRegs,
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x11fc#64)
        (ctx ∗ SendDropExitAt11fc pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rbExit)
        (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    let sp := rb0.sp - 0x1f80#64
    let padded := coinsTapePad tape
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x11e4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
        ptsToUninit sp 0x30 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        ChainSlotAt0x60 m.Block sp rb.x23 ∗
        ptsToUninit (sp + 0xb0#64) (0x1f20 - 0xb0) ∗
        SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
        SendResultOwn m.Block sretPtr .full (send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).1 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
          (spqrSendTapeAfter F K stateBs tape) ∗
        m.Heap pa sa)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  dsimp only
  set sp := rb0.sp - 0x1f80#64
  have hcode := ctx_spqr_send_code hctx
  have hven11f8 := hpl.no_veneers spqrSendCoinsAtom.id 0x11f8
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hrb_sp : regsOwn rb = regsOwn { rb with sp := sp } := by
    congr 1; cases rb; dsimp only at hsp_eq ⊢; subst hsp_eq; rfl
  rw [hrb_sp]
  have hfinish_11fc : ∀ (rbF : MachineRegs),
      rbF.sp = sp → rbF.x23 = rb.x23 → SimdCalleeSaved rb0 rbF →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x11fc#64)
        (ctx ∗ regsOwn rbF ∗ StackBelow sp calleeStack ∗
          ptsToUninit sp 0x60 ∗
          ChainSlotAt0x60 m.Block sp rb.x23 ∗
          ptsToUninit (sp + 0xb0#64) (0x1f20 - 0xb0) ∗
          SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
          SendResultOwn m.Block sretPtr .full
            (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 ∗
          RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
          CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
            (spqrSendTapeAfter F K stateBs tape) ∗
          m.Heap pa sa)
        (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
    intro rbF hspF hx23F hsimdF
    rw [← hx23F]
    by_cases hx23 : rbF.x23 = vecNoneNicheWord
    · refine Reaches.mono_pre ?_ (hdrop_exit rbF)
      unfold SendDropExitAt11fc ChainSlotAt0x60 SendDropChainAt1204
      simp only [hx23, ↓reduceIte]
      refine sepConj_mono_right _ ?_
      refine Entails.trans ?_ (sepExists_intro _ pa)
      refine Entails.trans ?_ (sepExists_intro _ sa)
      exact pure_sepConj_intro_left ⟨hspF, hsp0_al, hsp0_bnd, hsimdF, hpa, hsa⟩ (by sep_perm)
    · unfold ChainSlotAt0x60
      simp only [hx23, ↓reduceIte]
      refine reaches_merge_uninit sp 0x60 0x50 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit sp 0xb0 (0x1f20 - 0xb0) (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      refine Reaches.mono_pre ?_ (hdrop_exit rbF)
      unfold SendDropExitAt11fc SendEpilogueAt121c
      simp only [hx23, ↓reduceIte]
      rw [show 0xb0 + (0x1f20 - 0xb0) = 0x1f20 from rfl]
      refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ pa))
      refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ sa))
      refine Entails.trans ?_
        (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hspF, hsp0_al, hsp0_bnd, hsimdF, hpa, hsa⟩
          Entails.rfl))
      sep_perm
  cases hvn : stPb.versionNegotiation with
  | none =>
    unfold OptVersionNegotiationPBOwn
    dsimp only
    sym_open_inv as ⟨tail40⟩
    sym_steps to 0x11ec
    sym_branch _hlt
    refine reaches_forget_u64 (sp + 0x30#64) vecNoneNicheWord
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo (sp + 0x38#64) 40
      (by rw [show (sp + 0x30#64) + 8#64 = sp + 0x38#64 by bv_omega]; sep_frame; exact Entails.rfl)
      ‹_› ?_
    refine reaches_merge_uninit (sp + 0x30#64) 8 40 (by decide)
      (by rw [show (sp + 0x30#64) + 8#64 = sp + 0x38#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit sp 0x30 48 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbF
    refine Reaches.mono_pre ?_
      (hfinish_11fc rbF (by dsimp [rbF]) (by dsimp [rbF]) (by dsimp [rbF]; exact hsimd))
    rw [show 0x30 + 48 = 0x60 from rfl]
    sep_perm
  | some vn =>
    unfold OptVersionNegotiationPBOwn
    dsimp only
    unfold VersionNegotiationPBOwn
    sym_open_inv as ⟨pad4⟩
    refine reaches_bupd_at (OptChainParamsPBOwn ((sp + 0x30#64) + 0x18#64) .full vn.chainParams)
      (ptsToUninit ((sp + 0x30#64) + 0x18#64) 12) (by sep_frame; exact Entails.rfl)
      (uninit_of_optChainParamsPb ((sp + 0x30#64) + 0x18#64) vn.chainParams) ?_
    refine reaches_forget_ptsTo ((sp + 0x30#64) + 0x24#64) 4
      (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo ((sp + 0x30#64) + 0x28#64) 4
      (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo ((sp + 0x30#64) + 0x2c#64) 4
      (by sep_frame; exact Entails.rfl) ‹_› ?_
    refine reaches_merge_uninit ((sp + 0x30#64) + 0x18#64) 12 4 (by decide)
      (by rw [show ((sp + 0x30#64) + 0x18#64) + 12#64 = (sp + 0x30#64) + 0x24#64 by bv_omega]
          sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((sp + 0x30#64) + 0x18#64) 16 4 (by decide)
      (by rw [show ((sp + 0x30#64) + 0x18#64) + 16#64 = (sp + 0x30#64) + 0x28#64 by bv_omega]
          sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((sp + 0x30#64) + 0x18#64) 20 4 (by decide)
      (by rw [show ((sp + 0x30#64) + 0x18#64) + 20#64 = (sp + 0x30#64) + 0x2c#64 by bv_omega]
          sep_frame; exact Entails.rfl) ?_
    refine reaches_open_byteVec (sp + 0x30#64) vn.authKey (by sep_frame; exact Entails.rfl) ?_
    intro vnCap vnPtr hvnLe hvnLt63 _ _
    refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x11ec
    sym_branch hlt
    · by_cases hcap0 : vnCap = 0
      · subst hcap0
        simp only [↓reduceIte, Carbon.emp_sepConj]
        refine reaches_forget_vecHdr24 (sp + 0x30#64) 0#64 vnPtr (BitVec.ofNat 64 vn.authKey.length)
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (sp + 0x30#64) 24 24 (by decide)
          (by rw [show 20 + 4 = 24 from rfl]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit sp 0x30 48 (by decide)
          (by rw [show 24 + 24 = 48 from rfl]; sep_frame; exact Entails.rfl) ?_
        refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
        sym_bind_regs rbF
        refine Reaches.mono_pre ?_
          (hfinish_11fc rbF (by dsimp [rbF]) (by dsimp [rbF]) (by dsimp [rbF]; exact hsimd))
        rw [show 0x30 + 48 = 0x60 from rfl]
        sep_perm
      · exfalso
        have hf := slt_one_ofNat_pos (by omega : 1 ≤ vnCap) hvnLt63
        simp_all
    · by_cases hcap0 : vnCap = 0
      · subst hcap0; simp [slt_one_zero] at hlt
      · simp only [hcap0, ↓reduceIte]
        refine reaches_bupd_at
          (ptsTo vnPtr .full vn.authKey ∗
            (ptsToUninit (vnPtr + BitVec.ofNat 64 vn.authKey.length) (vnCap - vn.authKey.length) ∗
             m.Block vnPtr vnCap))
          (ptsToUninit vnPtr vnCap ∗ m.Block vnPtr vnCap)
          (by sep_frame; exact Entails.rfl) (reclaim_byteVec_buf m hvnLe hvnLt63) ?_
        rw [show (sp + 0x30#64) + 8#64 = sp + 0x38#64 by bv_omega]
        refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
        sym_steps to 0x11f8
        sym_call (dealloc_no_refund_ok m vnPtr vnCap pa sa m.freeStackNeed hdealloc)
        refine reaches_forget_vecHdr24 (sp + 0x30#64) (BitVec.ofNat 64 vnCap) vnPtr
          (BitVec.ofNat 64 vn.authKey.length)
          (by rw [show (sp + 0x30#64) + 8#64 = sp + 0x38#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (sp + 0x30#64) 24 24 (by decide)
          (by rw [show 20 + 4 = 24 from rfl]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit sp 0x30 48 (by decide)
          (by rw [show 24 + 24 = 48 from rfl]; sep_frame; exact Entails.rfl) ?_
        refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
        sym_bind_regs rbF
        have hcsCall : Carbon.CalleeSavedPreserved _ _ := ‹_›
        have hsimd1 := simdCalleeSaved_step hsimd hcsCall
        refine Reaches.mono_pre ?_
          (hfinish_11fc rbF (by dsimp [rbF])
            (by dsimp [rbF])
            (by dsimp [rbF]; exact hsimd1))
        rw [show 0x30 + 48 = 0x60 from rfl]
        sep_perm

/-! ## 3. `OptEsMovedRest` Deallocation (`0x0f2c..0x0f70`) -/

private theorem cleanup_0f60_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m m.freeStackNeed)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack pa sa esCap : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState)
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64)
    (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsimd : SimdCalleeSaved rb0 rb)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hfree_sn : m.freeStackNeed ≤ calleeStack)
    (hes_ne : rb.x27 ≠ 0#64)
    (hdrop_exit : ∀ rbExit : MachineRegs,
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x11fc#64)
        (ctx ∗ SendDropExitAt11fc pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rbExit)
        (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0f60#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
        ptsToUninit rb.x27 esCap ∗ m.Block rb.x27 esCap ∗
        ptsToUninit sp 0x30 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        ChainSlotAt0x60 m.Block sp rb.x23 ∗
        ptsToUninit (sp + 0xb0#64) (0x1f20 - 0xb0) ∗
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
  have hven0f6c := hpl.no_veneers spqrSendCoinsAtom.id 0x0f6c
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hrb_sp : regsOwn rb = regsOwn { rb with sp := sp } := by
    congr 1; cases rb; dsimp only at hsp_eq ⊢; subst hsp_eq; rfl
  rw [hrb_sp]
  sym_steps to 0x0f6c
  sym_call (dealloc_no_refund_ok m rb.x27 esCap pa sa m.freeStackNeed hdealloc)
  sym_steps to 0x11e4
  sym_bind_regs rbF
  have hcs : Carbon.CalleeSavedPreserved _ _ := ‹_›
  have hsimd1 := simdCalleeSaved_step hsimd hcs
  have hx23 : rbF.x23 = rb.x23 := by dsimp [rbF]
  rw [← hx23]
  refine Reaches.mono_pre ?_
    (cleanup_11e4_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape
      physAvail slotsAvail physNeed slotsNeed calleeStack pa sa rb0 rbF stPb
      (by dsimp [rbF]) hsp0_al hsp0_bnd
      (by dsimp [rbF]; exact hsimd1) hpa hsa hfree_sn hdrop_exit)
  sep_perm

private theorem cleanup_0f2c_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m m.freeStackNeed)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape esBs16 : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack pa sa : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (optEs : Option EpochSecret)
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64)
    (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsimd : SimdCalleeSaved rb0 rb)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hfree_sn : m.freeStackNeed ≤ calleeStack)
    (hdrop_exit : ∀ rbExit : MachineRegs,
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x11fc#64)
        (ctx ∗ SendDropExitAt11fc pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rbExit)
        (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0f2c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
        OptEsMovedRest m.Block rb.x21 rb.x27 esBs16 optEs ∗
        ptsToUninit sp 0x30 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        ChainSlotAt0x60 m.Block sp rb.x23 ∗
        ptsToUninit (sp + 0xb0#64) (0x1f20 - 0xb0) ∗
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
  cases optEs with
  | none =>
    unfold OptEsMovedRest; dsimp only
    refine reaches_pull ⌜rb.x21 = vecNoneNicheWord⌝ (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.pure_left fun hx21 => ?_
    refine reaches_to_ctx_regs ctx rb (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x0f34
    sym_branch hlo
    · exfalso; rw [hx21] at hlo; simp [vecNoneNicheWord] at hlo
    · sym_steps to 0x11e4
      sym_bind_regs rbF
      have hx23F : rbF.x23 = rb.x23 := by dsimp [rbF]
      rw [← hx23F]
      refine Reaches.mono_pre ?_
        (cleanup_11e4_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape
          physAvail slotsAvail physNeed slotsNeed calleeStack pa sa rb0 rbF stPb
          (by dsimp [rbF]; exact hsp_eq) hsp0_al hsp0_bnd (by dsimp [rbF]; exact hsimd)
          hpa hsa hfree_sn hdrop_exit)
      sep_perm
  | some es =>
    refine reaches_pull (OptEsMovedRest m.Block rb.x21 rb.x27 esBs16 (some es))
      (by sep_frame; exact Entails.rfl) ?_
    unfold OptEsMovedRest; dsimp only
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun esCap => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hx21, hesLe, hesLt63, hesNe, _, _⟩ => ?_
    by_cases hcap0 : esCap = 0
    · subst hcap0
      simp only [↓reduceIte, Carbon.emp_sepConj]
      refine reaches_to_ctx_regs ctx rb (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x0f34
      sym_branch hlo
      · exfalso; rw [hx21] at hlo; simp at hlo
      · sym_steps to 0x11e4
        sym_bind_regs rbF
        have hx23F : rbF.x23 = rb.x23 := by dsimp [rbF]
        rw [← hx23F]
        refine Reaches.mono_pre ?_
          (cleanup_11e4_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr dqState dqTape
            stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack pa sa rb0 rbF stPb
            (by dsimp [rbF]; exact hsp_eq) hsp0_al hsp0_bnd (by dsimp [rbF]; exact hsimd)
            hpa hsa hfree_sn hdrop_exit)
        sep_perm
    · simp only [hcap0, ↓reduceIte]
      refine reaches_bupd_at
        (ptsTo rb.x27 .full es.secret ∗
          (ptsToUninit (rb.x27 + BitVec.ofNat 64 es.secret.length) (esCap - es.secret.length) ∗
           m.Block rb.x27 esCap))
        (ptsToUninit rb.x27 esCap ∗ m.Block rb.x27 esCap)
        (by sep_frame; exact Entails.rfl) (reclaim_byteVec_buf m hesLe hesLt63) ?_
      refine reaches_to_ctx_regs ctx rb (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x0f34
      sym_branch hlo
      · sym_bind_regs rbF
        have hx23F : rbF.x23 = rb.x23 := by dsimp [rbF]
        have hx27F : rbF.x27 = rb.x27 := by dsimp [rbF]
        rw [← hx23F, ← hx27F]
        refine Reaches.mono_pre ?_
          (cleanup_0f60_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr dqState dqTape
            stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack pa sa esCap rb0 rbF stPb
            (by dsimp [rbF]; exact hsp_eq) hsp0_al hsp0_bnd (by dsimp [rbF]; exact hsimd)
            hpa hsa hfree_sn (by rw [hx27F]; exact hesNe) hdrop_exit)
        sep_perm
      · exfalso
        rw [hx21] at hlo
        simp at hlo; omega

private theorem cleanup_0f54_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m m.freeStackNeed)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape esBs16 : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack pa sa : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (optEs : Option EpochSecret)
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64)
    (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsimd : SimdCalleeSaved rb0 rb)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hfree_sn : m.freeStackNeed ≤ calleeStack)
    (hdrop_exit : ∀ rbExit : MachineRegs,
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x11fc#64)
        (ctx ∗ SendDropExitAt11fc pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rbExit)
        (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0f54#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
        OptEsMovedRest m.Block rb.x21 rb.x27 esBs16 optEs ∗
        ptsToUninit sp 0x30 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        ChainSlotAt0x60 m.Block sp rb.x23 ∗
        ptsToUninit (sp + 0xb0#64) (0x1f20 - 0xb0) ∗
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
  cases optEs with
  | none =>
    unfold OptEsMovedRest; dsimp only
    refine reaches_pull ⌜rb.x21 = vecNoneNicheWord⌝ (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.pure_left fun hx21 => ?_
    refine reaches_to_ctx_regs ctx rb (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x0f5c
    sym_branch hhs
    · sym_bind_regs rbF
      have hx23F : rbF.x23 = rb.x23 := by dsimp [rbF]
      rw [← hx23F]
      refine Reaches.mono_pre ?_
        (cleanup_11e4_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape
          physAvail slotsAvail physNeed slotsNeed calleeStack pa sa rb0 rbF stPb
          (by dsimp [rbF]; exact hsp_eq) hsp0_al hsp0_bnd (by dsimp [rbF]; exact hsimd)
          hpa hsa hfree_sn hdrop_exit)
      sep_perm
    · exfalso; rw [hx21] at hhs; simp [vecNoneNicheWord] at hhs
  | some es =>
    refine reaches_pull (OptEsMovedRest m.Block rb.x21 rb.x27 esBs16 (some es))
      (by sep_frame; exact Entails.rfl) ?_
    unfold OptEsMovedRest; dsimp only
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun esCap => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hx21, hesLe, hesLt63, hesNe, _, _⟩ => ?_
    by_cases hcap0 : esCap = 0
    · subst hcap0
      simp only [↓reduceIte, Carbon.emp_sepConj]
      refine reaches_to_ctx_regs ctx rb (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x0f5c
      sym_branch hhs
      · sym_bind_regs rbF
        have hx23F : rbF.x23 = rb.x23 := by dsimp [rbF]
        rw [← hx23F]
        refine Reaches.mono_pre ?_
          (cleanup_11e4_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr dqState dqTape
            stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack pa sa rb0 rbF stPb
            (by dsimp [rbF]; exact hsp_eq) hsp0_al hsp0_bnd (by dsimp [rbF]; exact hsimd)
            hpa hsa hfree_sn hdrop_exit)
        sep_perm
      · exfalso; rw [hx21] at hhs; simp at hhs
    · simp only [hcap0, ↓reduceIte]
      refine reaches_bupd_at
        (ptsTo rb.x27 .full es.secret ∗
          (ptsToUninit (rb.x27 + BitVec.ofNat 64 es.secret.length) (esCap - es.secret.length) ∗
           m.Block rb.x27 esCap))
        (ptsToUninit rb.x27 esCap ∗ m.Block rb.x27 esCap)
        (by sep_frame; exact Entails.rfl) (reclaim_byteVec_buf m hesLe hesLt63) ?_
      refine reaches_to_ctx_regs ctx rb (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x0f5c
      sym_branch hhs
      · exfalso
        rw [hx21] at hhs
        simp at hhs; omega
      · sym_bind_regs rbF
        have hx23F : rbF.x23 = rb.x23 := by dsimp [rbF]
        have hx27F : rbF.x27 = rb.x27 := by dsimp [rbF]
        rw [← hx23F, ← hx27F]
        refine Reaches.mono_pre ?_
          (cleanup_0f60_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr dqState dqTape
            stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack pa sa esCap rb0 rbF stPb
            (by dsimp [rbF]; exact hsp_eq) hsp0_al hsp0_bnd (by dsimp [rbF]; exact hsimd)
            hpa hsa hfree_sn (by rw [hx27F]; exact hesNe) hdrop_exit)
        sep_perm

/-! ## 4. Error Paths `0x0f14` & `0x0f3c` -/

private theorem writeSlice_zero_exact {xs patch : List (BitVec 8)} (h : xs.length = patch.length) :
    Carbon.Pure.writeSlice xs 0 patch = patch := by
  simp [Carbon.Pure.writeSlice, h]

/-- Shared error tail `0x0f14..0x0f38` writing `SendResultOwn ... (.error (.err err))` from `v0` and
`x8`, dropping `StatesOwn`, and cleaning up `optEs` + `vn`. -/
theorem cleanup_0f14_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m m.freeStackNeed)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape esBs16 errBs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack pa sa : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState)
    (stOut : States spqrPolyApi (spqrAuthApi F)) (optEs : Option EpochSecret) (err : Error)
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64)
    (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsimd : SimdCalleeSaved rb0 rb)
    (hx19 : rb.x19 = sretPtr)
    (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (herr24 : errBs.length = 24)
    (hq0 : leBytes128 rb.simd.v0 = errBs.take 16)
    (hx8 : leBytes64 rb.x8 = errBs.drop 16)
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
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0f14#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
        ptsToUninit sretPtr 0x48 ∗
        SpqrErrorRest err errBs ∗
        OptEsMovedRest m.Block rb.x21 rb.x27 esBs16 optEs ∗
        ptsToUninit sp 0x30 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        ChainSlotAt0x60 m.Block sp rb.x23 ∗
        ptsToUninit (sp + 0xb0#64) 0xe0 ∗
        StatesOwn m.Block (sp + 0x190#64) .full stOut ∗
        ptsToUninit (sp + 0x530#64) (0x1f20 - 0x530) ∗
        SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
          (spqrSendTapeAfter F K stateBs tape) ∗
        m.Heap pa sa)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  dsimp only
  set sp := rb0.sp - 0x1f80#64
  have hcode := ctx_spqr_send_code hctx
  have hven0f28 := hpl.no_veneers spqrSendCoinsAtom.id 0x0f28
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hrb : regsOwn rb = regsOwn { rb with sp := sp, x19 := sretPtr } := by
    congr 1; cases rb; dsimp only at hsp_eq hx19 ⊢; subst hsp_eq hx19; rfl
  rw [hrb]
  refine reaches_pull (ptsToUninit sretPtr 0x48) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.materialize_uninit sretPtr 0x48 fun sretInit hsret72 => ?_
  rw [split_sret72_q0_u64 sretPtr hsret_bnd hsret72]
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x0f28
  sym_call (drop_states_fixed_ok m (sp + 0x190#64) stOut pa sa m.freeStackNeed hpl hctx hdealloc)
  refine reaches_merge_uninit (sp + 0xb0#64) 0xe0 0x3a0 (by decide)
    (by rw [show (sp + 0xb0#64) + 0xe0#64 = sp + 0x190#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0xb0#64) 0x480 (0x1f20 - 0x530) (by decide)
    (by rw [show 0xe0 + 0x3a0 = 0x480 from rfl,
            show (sp + 0xb0#64) + 0x480#64 = sp + 0x530#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  have herr_merge : (ptsTo (sretPtr + 8#64) .full (leBytes128 rb.simd.v0) ∗
      ptsTo (sretPtr + 0x18#64) .full (leBytes64 rb.x8)) =
      ptsTo (sretPtr + 8#64) .full errBs := by
    rw [hq0, hx8]
    have ha := Carbon.ptsTo_append (addr := sretPtr + 8#64) (dq := .full)
      (bs1 := errBs.take 16) (bs2 := errBs.drop 16) (by simp [herr24])
    rw [List.take_append_drop, show (errBs.take 16).length = 16 by simp [herr24],
        show (sretPtr + 8#64) + 16#64 = sretPtr + 0x18#64 by bv_omega] at ha
    exact ha.symm
  have hsret_pack :
      (ptsTo sretPtr .full (Carbon.Pure.writeSlice (sretInit.take 8) 0 (leBytes64 0xffffffffffffffff#64)) ∗
       (ptsTo (sretPtr + 8#64) .full (Carbon.Pure.writeSlice ((sretInit.drop 8).take 16) 0 (leBytes128 rb.simd.v0)) ∗
        ptsTo (sretPtr + 0x18#64) .full (Carbon.Pure.writeSlice ((sretInit.drop 24).take 8) 0 (leBytes64 rb.x8))) ∗
       SpqrErrorRest err errBs ∗
       ptsTo (sretPtr + 0x20#64) .full (sretInit.drop 32)) ⊢
      SendResultOwn m.Block sretPtr .full
        (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 := by
    rw [writeSlice_zero_exact (by simp [hsret72]), writeSlice_zero_exact (by simp [hsret72]),
        writeSlice_zero_exact (by simp [hsret72]), herr_merge, hres_eq]
    change (ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsTo (sretPtr + 8#64) .full errBs ∗
      SpqrErrorRest err errBs ∗ ptsTo (sretPtr + 0x20#64) .full (sretInit.drop 32)) ⊢ _
    exact sendResultOwn_err_of_raw24 m.Block sretPtr err errBs (sretInit.drop 32)
      hsret_bnd (by simp [hsret72])
  refine reaches_entails_at _ _ (by sep_frame; exact Entails.rfl) hsret_pack ?_
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rbAfter
  have hcs : Carbon.CalleeSavedPreserved _ _ := ‹_›
  have hsimd1 := simdCalleeSaved_step hsimd hcs
  have hx21 : rbAfter.x21 = rb.x21 := by dsimp [rbAfter]
  have hx23 : rbAfter.x23 = rb.x23 := by dsimp [rbAfter]
  have hx27 : rbAfter.x27 = rb.x27 := by dsimp [rbAfter]
  rw [← hx21, ← hx23, ← hx27]
  refine Reaches.mono_pre ?_
    (cleanup_0f2c_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape esBs16 physAvail slotsAvail physNeed slotsNeed calleeStack pa sa
      rb0 rbAfter stPb optEs (by dsimp [rbAfter]) hsp0_al hsp0_bnd
      (by dsimp [rbAfter]; exact hsimd1) hpa hsa (by omega) hdrop_exit)
  rw [show 0x480 + (0x1f20 - 0x530) = 0x1f20 - 0xb0 from rfl]
  sep_perm

/-- Executes `0x0f3c..0x0f70` (`missingChainAndNegotiation` -> `Error.chainNotAvailable`), drops
`StatesOwn`, cleans up `optEs` and `vn`, and closes into `hdrop_exit`. -/
theorem cleanup_0f3c_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m m.freeStackNeed)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape esBs16 : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack pa sa : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState)
    (stOut : States spqrPolyApi (spqrAuthApi F)) (optEs : Option EpochSecret)
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64)
    (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsimd : SimdCalleeSaved rb0 rb)
    (hx19 : rb.x19 = sretPtr)
    (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (hres_eq : (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 =
      .error (.err .chainNotAvailable))
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hstates_sn : 64 + m.freeStackNeed ≤ calleeStack)
    (hdrop_exit : ∀ rbExit : MachineRegs,
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x11fc#64)
        (ctx ∗ SendDropExitAt11fc pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rbExit)
        (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0f3c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
        ptsToUninit sretPtr 0x48 ∗
        OptEsMovedRest m.Block rb.x21 rb.x27 esBs16 optEs ∗
        ptsToUninit sp 0x30 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        ChainSlotAt0x60 m.Block sp rb.x23 ∗
        ptsToUninit (sp + 0xb0#64) 0xe0 ∗
        StatesOwn m.Block (sp + 0x190#64) .full stOut ∗
        ptsToUninit (sp + 0x530#64) (0x1f20 - 0x530) ∗
        SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
          (spqrSendTapeAfter F K stateBs tape) ∗
        m.Heap pa sa)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  dsimp only
  set sp := rb0.sp - 0x1f80#64
  have hcode := ctx_spqr_send_code hctx
  have hven0f50 := hpl.no_veneers spqrSendCoinsAtom.id 0x0f50
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hrb : regsOwn rb = regsOwn { rb with sp := sp, x19 := sretPtr } := by
    congr 1; cases rb; dsimp only at hsp_eq hx19 ⊢; subst hsp_eq hx19; rfl
  rw [hrb]
  refine reaches_pull (ptsToUninit sretPtr 0x48) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.materialize_uninit sretPtr 0x48 fun sretInit hsret72 => ?_
  rw [split_sret72_u8 sretPtr hsret_bnd hsret72]
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x0f50
  sym_call (drop_states_fixed_ok m (sp + 0x190#64) stOut pa sa m.freeStackNeed hpl hctx hdealloc)
  refine reaches_merge_uninit (sp + 0xb0#64) 0xe0 0x3a0 (by decide)
    (by rw [show (sp + 0xb0#64) + 0xe0#64 = sp + 0x190#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0xb0#64) 0x480 (0x1f20 - 0x530) (by decide)
    (by rw [show 0xe0 + 0x3a0 = 0x480 from rfl,
            show (sp + 0xb0#64) + 0x480#64 = sp + 0x530#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  have hsret_pack :
      (ptsTo sretPtr .full (Carbon.Pure.writeSlice (sretInit.take 8) 0 (leBytes64 0xffffffffffffffff#64)) ∗
       ptsTo (sretPtr + 8#64) .full (Carbon.Pure.writeSlice ((sretInit.drop 8).take 1) 0
         [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 15#64))]) ∗
       ptsTo (sretPtr + 9#64) .full ((sretInit.drop 9).take 23) ∗
       ptsTo (sretPtr + 0x20#64) .full (sretInit.drop 32)) ⊢
      SendResultOwn m.Block sretPtr .full
        (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 := by
    rw [writeSlice_zero_exact (by simp [hsret72]), writeSlice_zero_exact (by simp [hsret72]), hres_eq]
    change (ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToU8 (sretPtr + 8#64) .full 0x0f#8 ∗
      ptsTo (sretPtr + 9#64) .full ((sretInit.drop 9).take 23) ∗
      ptsTo (sretPtr + 0x20#64) .full (sretInit.drop 32)) ⊢ _
    exact sendResultOwn_chainNotAvailable m.Block sretPtr
      ((sretInit.drop 9).take 23) (sretInit.drop 32) hsret_bnd
      (by simp [hsret72]) (by simp [hsret72])
  refine reaches_entails_at _ _ (by sep_frame; exact Entails.rfl) hsret_pack ?_
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rbAfter
  have hcs : Carbon.CalleeSavedPreserved _ _ := ‹_›
  have hsimd1 := simdCalleeSaved_step hsimd hcs
  have hx21 : rbAfter.x21 = rb.x21 := by dsimp [rbAfter]
  have hx23 : rbAfter.x23 = rb.x23 := by dsimp [rbAfter]
  have hx27 : rbAfter.x27 = rb.x27 := by dsimp [rbAfter]
  rw [← hx21, ← hx23, ← hx27]
  refine Reaches.mono_pre ?_
    (cleanup_0f54_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape esBs16 physAvail slotsAvail physNeed slotsNeed calleeStack pa sa
      rb0 rbAfter stPb optEs (by dsimp [rbAfter]) hsp0_al hsp0_bnd
      (by dsimp [rbAfter]; exact hsimd1) hpa hsa (by omega) hdrop_exit)
  rw [show 0x480 + (0x1f20 - 0x530) = 0x1f20 - 0xb0 from rfl]; sep_perm
end LibsignalBinary.Proofs.Cli.SpqrSendChainCleanup
