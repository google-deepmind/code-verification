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
public import LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.SpqrSendDropPb

/-! # Chain & Exit Drop Closures (`0x1204`, `0x11fc`) & `V1State` Drop Helpers (`Cli.SpqrSendStateDropBase`) — [LibsignalBinary](../../../README.md) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendStateDropBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU32
  ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt bupd_intro bupd_sepConj sepConj_assoc
  sepConj_elim_right sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_sepConj_left
  pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.LibsignalSession (ShaCompress)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem ChainPB ChainParamsPB V1State send spqrDeps spqrHkdfWith
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  spqrSendCoinsAtom spqrSendCoinsJtAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn ChainEpochPBSliceOwn ChainPBOwn OptChainPBOwn OptChainParamsPBOwn
  VersionNegotiationPBOwn OptVersionNegotiationPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  OptProtoAuthenticatorOwn OptUnchunkedCt1SentPBOwn UnchunkedCt1SentPBOwn SendResultOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad spqrSendTapeAfter)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (spqrSendNextPtrAfter)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  DeallocOk freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  dropGlueFixedSpec_frameX16 dropGlueFixedSpec_frameX30
  cap_ofNat64_eq_zero_iff ofNat64_add_k_ne_zero
  callee_saved_regs_eq regs_with_sp regs_with_sp_x19 regs_with_sp_x19_x20
  reaches_open_byteVec reaches_forget_ptsTo reaches_merge_uninit reaches_forget_vecHdr24
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf (
  CsAboveX22 reaches_open_niche reaches_forget_niche_tail uninit_of_optChainParamsPb
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropPb (
  drop_pb_chain_fixed_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (
  SimdCalleeSaved simdCalleeSaved_of_call SavedCalleeRegsOwn
  SendExitPost SendEpilogueAt121c SendDropChainAt1204 SendDropExitAt11fc
  send_epilogue_121c_ok
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueFixedSpec_frameX16 dropGlueFixedSpec_frameX30
attribute [local irreducible]
  RustVecU8Own SavedCalleeRegsOwn SendResultOwn CoinsState
/-! ## 1. Context Extraction, Register Invariants, BitVec Guards, & Peek Helpers -/
theorem ctx_send_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
theorem ctx_send_jt {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded spqrSendCoinsJtAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)
/-- Register invariant preserved across `0x18bc..0x11fc`: `sp`, `x23`, and `d8..d15`. -/
@[expose] def DropRegsInv (rb0 : MachineRegs) (sp x23 : BitVec 64) (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧ rb.x23 = x23 ∧ SimdCalleeSaved rb0 rb
theorem simdCalleeSaved_of_simd_eq {rb0 r1 r2 : MachineRegs}
    (h : SimdCalleeSaved rb0 r1) (hsimd : r2.simd = r1.simd := by rfl) :
    SimdCalleeSaved rb0 r2 := by
  unfold SimdCalleeSaved at h ⊢
  rw [hsimd]
  exact h
theorem dropRegsInv_of_step {rb0 rb rb' : MachineRegs} {sp x23 : BitVec 64}
    (hinv : DropRegsInv rb0 sp x23 rb)
    (hsp : rb'.sp = sp := by rfl)
    (hx23 : rb'.x23 = rb.x23 := by rfl)
    (hsimd : rb'.simd = rb.simd := by rfl) :
    DropRegsInv rb0 sp x23 rb' :=
  ⟨hsp, hx23.trans hinv.2.1, simdCalleeSaved_of_simd_eq hinv.2.2 hsimd⟩
theorem dropRegsInv_of_cs {rb0 rb rbFrame rbRet : MachineRegs} {sp x23 : BitVec 64}
    (hcs : CalleeSavedPreserved rbFrame rbRet)
    (hsp : rbFrame.sp = sp) (hx23 : rbFrame.x23 = x23)
    (hsimd : SimdCalleeSaved rb0 rb)
    (hsimd_eq : rbFrame.simd = rb.simd := by rfl) :
    DropRegsInv rb0 sp x23 rbRet := by
  have heq := callee_saved_regs_eq hcs
  refine ⟨?_, ?_, simdCalleeSaved_of_call (simdCalleeSaved_of_simd_eq hsimd hsimd_eq) hcs⟩
  · rw [← heq]; exact hsp
  · rw [← heq]; exact hx23
theorem dropRegsInv_of_cs22 {rb0 rb rbAnchor rbRet : MachineRegs} {sp x23 : BitVec 64}
    (hcs22 : CsAboveX22 rbAnchor rbRet)
    (hsp : rbRet.sp = sp) (hx23 : rbAnchor.x23 = x23)
    (hsimd : SimdCalleeSaved rb0 rb)
    (hsimd_eq : rbAnchor.simd = rb.simd := by rfl) :
    DropRegsInv rb0 sp x23 rbRet := by
  let rbMid : MachineRegs :=
    { rbAnchor with x19 := rbRet.x19, x20 := rbRet.x20, x21 := rbRet.x21, x22 := rbRet.x22,
                    x29 := rbRet.x29, sp := rbRet.sp }
  have hcs : CalleeSavedPreserved rbMid rbRet := hcs22
  have hsimdMid : SimdCalleeSaved rb0 rbMid := simdCalleeSaved_of_simd_eq hsimd hsimd_eq
  have heq := callee_saved_regs_eq hcs
  refine ⟨hsp, ?_, simdCalleeSaved_of_call hsimdMid hcs⟩
  rw [← heq]; exact hx23
theorem reaches_forget_optChainParamsPb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (opt : Option ChainParamsPB) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptChainParamsPBOwn p .full opt ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 12 ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.bupd_left
    (Entails.trans (sepConj_mono_left R (uninit_of_optChainParamsPb p opt))
      (Entails.trans (sepConj_mono_right _ (bupd_intro R)) (bupd_sepConj _ _))) hk)
theorem ct1Sampled_add3_lt_2_false {w : BitVec 64}
    (hw : w = vecNoneNicheWord ∨ ∃ cap : Nat, cap < 2 ^ 63 ∧ w = BitVec.ofNat 64 cap) :
    decide (w + 3#64 < 2#64) = false := by
  rcases hw with rfl | ⟨cap, hcap, rfl⟩
  · rfl
  · simp only [decide_eq_false_iff_not]; bv_omega
theorem ct1Sampled_xor_lt_11_false {w : BitVec 64}
    (hw : w = vecNoneNicheWord ∨ ∃ cap : Nat, cap < 2 ^ 63 ∧ w = BitVec.ofNat 64 cap) :
    decide ((w ^^^ 0x8000000000000000#64) < 0xb#64) = false := by
  rcases hw with rfl | ⟨cap, hcap, rfl⟩
  · rfl
  · simp only [decide_eq_false_iff_not]
    intro hlt
    have hmsb_true : (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).msb = true := by
      rw [BitVec.msb_xor, BitVec.msb_eq_false_iff_two_mul_lt.mpr (by simp; omega)]
      rfl
    have hmsb_false : (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]
      have hlt' : (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).toNat < 11 := hlt
      omega
    rw [hmsb_true] at hmsb_false
    cases hmsb_false
theorem reaches_peek_chainPb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (pb : ChainPB) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ChainPBOwn block p .full pb ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ rest) ⊢ ChainPBOwn block p .full pb) →
      Reaches onExit pc ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ rest) ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; unfold ChainPBOwn
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun bufPtr => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun hpure => ?_
  have hcap : cap < 2 ^ 63 := by omega
  let restOwn : SepProp :=
    ptsToU64 (p + 8#64) .full bufPtr ∗
    ptsToU64 (p + 0x10#64) .full (BitVec.ofNat 64 pb.links.length) ∗
    (if cap = 0 then emp
     else ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
       (if Dfrac.full = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112))
            ((cap - pb.links.length) * 112) ∗
          block bufPtr (cap * 112)
        else emp)) ∗
    SpqrByteVecOwn block (p + 0x18#64) .full pb.nextRoot ∗
    ptsToU64 (p + 0x30#64) .full pb.currentEpoch ∗
    ptsToU64 (p + 0x38#64) .full pb.sendEpoch ∗
    OptChainParamsPBOwn (p + 0x40#64) .full pb.params ∗
    ptsToU32 (p + 0x4c#64) .full pb.direction
  have hrep : (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ restOwn) ⊢ ChainPBOwn block p .full pb := by
    unfold ChainPBOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left hpure (by dsimp only [restOwn]; sep_perm)
  exact Reaches.mono_pre (by dsimp only [restOwn]; sep_perm) (hk cap restOwn hcap hrep)
theorem reaches_peek_optCt1SentPb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (opt : Option V1State.Unchunked.Ct1Sent) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptUnchunkedCt1SentPBOwn block p .full opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      (w = vecNoneNicheWord ∨ ∃ cap : Nat, cap < 2 ^ 63 ∧ w = BitVec.ofNat 64 cap) →
      ((ptsToU64 p .full w ∗ rest) ⊢ OptUnchunkedCt1SentPBOwn block p .full opt) →
      Reaches onExit pc ((ptsToU64 p .full w ∗ rest) ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  cases opt with
  | none =>
    unfold OptUnchunkedCt1SentPBOwn
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
    rw [sepConj_assoc]; refine Reaches.pure_left fun hpure => ?_
    let restOwn : SepProp := ptsTo (p + 8#64) .full tail
    have hrep : (ptsToU64 p .full vecNoneNicheWord ∗ restOwn) ⊢
        OptUnchunkedCt1SentPBOwn block p .full none := by
      unfold OptUnchunkedCt1SentPBOwn
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hpure (by dsimp only [restOwn]; sep_perm)
    exact Reaches.mono_pre (by dsimp only [restOwn]; sep_perm)
      (hk vecNoneNicheWord restOwn (Or.inl rfl) hrep)
  | some u =>
    unfold OptUnchunkedCt1SentPBOwn UnchunkedCt1SentPBOwn
    rw [sepConj_assoc]; refine Reaches.pure_left fun hbnd80 => ?_
    refine reaches_open_byteVec p u.hdr (by sep_frame; exact Entails.rfl)
      fun cap bufPtr hlen hcap hbnz hbnd => ?_
    let hdrRest : SepProp :=
      ptsToU64 (p + 8#64) .full bufPtr ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 u.hdr.length) ∗
      (if cap = 0 then emp else ptsTo bufPtr .full u.hdr ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 u.hdr.length) (cap - u.hdr.length) ∗
        block bufPtr cap)
    let restOwn : SepProp :=
      hdrRest ∗
      SpqrByteVecOwn block (p + 0x18#64) .full u.es ∗
      SpqrByteVecOwn block (p + 0x30#64) .full u.ct1 ∗
      OptProtoAuthenticatorOwn block (p + 0x48#64) .full u.auth ∗
      ptsToU64 (p + 0x78#64) .full u.epoch
    have hhdr : (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ hdrRest) ⊢
        SpqrByteVecOwn block p .full u.hdr := by
      unfold SpqrByteVecOwn LibsignalBinary.Proofs.Protocol.DefsLayout.RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ cap)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      have hp24 : p.toNat + 24 ≤ 2 ^ 64 := by omega
      exact pure_sepConj_intro_left ⟨hp24, hlen, hcap, hbnz, hbnd⟩
        (by dsimp only [hdrRest]; simp only [ ↓reduceIte ]; sep_perm)
    have hrep : (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ restOwn) ⊢
        OptUnchunkedCt1SentPBOwn block p .full (some u) := by
      unfold OptUnchunkedCt1SentPBOwn UnchunkedCt1SentPBOwn
      refine pure_sepConj_intro_left hbnd80 ?_
      refine Entails.trans (by dsimp only [restOwn]; sep_perm :
        _ ⊢ (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ hdrRest) ∗
          (SpqrByteVecOwn block (p + 0x18#64) .full u.es ∗
            SpqrByteVecOwn block (p + 0x30#64) .full u.ct1 ∗
            OptProtoAuthenticatorOwn block (p + 0x48#64) .full u.auth ∗
            ptsToU64 (p + 0x78#64) .full u.epoch)) ?_
      exact sepConj_mono_left _ hhdr
    exact Reaches.mono_pre (by dsimp only [restOwn, hdrRest]; sep_perm)
      (hk (BitVec.ofNat 64 cap) restOwn (Or.inr ⟨cap, hcap, rfl⟩) hrep)
attribute [local irreducible] ChainPBOwn
/-- Merges `ptsToUninit p1 m ∗ ptsToUninit p2 n` into `ptsToUninit p1 total` without rewriting
addresses across ambient `SepProp` hypotheses (avoiding `whnf` on `spqrSendCoinsAtom`). -/
theorem reaches_merge_uninit_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {post : BitVec 64 → SepProp}
    (p1 p2 : BitVec 64) (m n total : Nat)
    (hp : p1 + BitVec.ofNat 64 m = p2)
    (htot : m + n = total)
    (hbnd : total ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsToUninit p1 m ∗ ptsToUninit p2 n) ∗ Frame)
    (hk : Reaches onExit pc (ptsToUninit p1 total ∗ Frame) post) :
    Reaches onExit pc P post := by
  subst hp; subst htot
  exact reaches_merge_uninit p1 m n hbnd hperm hk
/-! ## 2. Cut-Point Closures at `0x1204` (`send_drop_chain_1204_ok`) & `0x11fc` (`send_drop_exit_11fc_ok`) -/
private theorem pack_epilogue_121c (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack physAfter slotsAfter : Nat)
    (rb0 rb1 : MachineRegs)
    (ctx : SepProp)
    (hsp1 : rb1.sp = rb0.sp - 0x1f80#64)
    (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsimd1 : SimdCalleeSaved rb0 rb1)
    (hpa : physAvail - physNeed ≤ physAfter)
    (hsa : slotsAvail - slotsNeed ≤ slotsAfter) :
    (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 0x1f80#64) calleeStack ∗
      ptsToUninit (rb0.sp - 0x1f80#64) 0x1f20 ∗
      SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
      SendResultOwn block sretPtr .full
        (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 ∗
      RustVecU8Own block stateHdrPtr dqState stateBs ∗
      CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
        (spqrSendTapeAfter F K stateBs tape) ∗
      heap physAfter slotsAfter) ⊢
    (ctx ∗ SendEpilogueAt121c pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rb1) := by
  dsimp only [SendEpilogueAt121c]
  refine sepConj_mono_right ctx ?_
  refine Entails.trans ?_ (sepExists_intro _ physAfter)
  refine Entails.trans ?_ (sepExists_intro _ slotsAfter)
  exact pure_sepConj_intro_left ⟨hsp1, hsp_al, hsp_bnd, hsimd1, hpa, hsa⟩ Entails.rfl
/-- `0x1204` fast-path closure when `optChain = none` (`0` stack/dealloc hypotheses needed). -/
theorem send_drop_chain_1204_none_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack : Nat)
    (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1204#64)
      (ctx ∗ SendDropChainAt1204 pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rb none)
      (SendExitPost pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  dsimp only [SendDropChainAt1204, OptChainPBOwn]
  sym_open_inv as ⟨physAfter, slotsAfter, tail, hsp, hsp_al, hsp_bnd, hsimd, hpa, hsa, _, htail⟩
  have hsp_align : (rb0.sp - 0x1f80#64).toNat % 16 = 0 := by bv_omega
  rw [regs_with_sp hsp]
  sym_steps to 0x121c
  refine reaches_forget_niche_tail (rb0.sp - 0x1f80#64 + 0x60#64) vecNoneNicheWord 0x50
    (by sep_frame; exact Entails.rfl) (by omega) (by decide) ?_
  refine reaches_merge_uninit (rb0.sp - 0x1f80#64) 0x60 0x50 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show (0x60 + 0x50 : Nat) = 0xb0 from rfl]
  refine reaches_merge_uninit (rb0.sp - 0x1f80#64) 0xb0 (0x1f20 - 0xb0) (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show (0xb0 + (0x1f20 - 0xb0) : Nat) = 0x1f20 from rfl]
  sym_bind_regs rb1
  refine Reaches.mono_pre ?_
    (send_epilogue_121c_ok F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rb1 hcode)
  exact Entails.trans (by sep_perm)
    (pack_epilogue_121c pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack physAfter slotsAfter
      rb0 rb1 ctx rfl hsp_al hsp_bnd hsimd hpa hsa)
/-- Full `0x1204` chain-drop closure for arbitrary `optChain : Option ChainPB` (`0-sorry`). -/
theorem send_drop_chain_1204_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack deallocSN : Nat)
    (rb0 rb : MachineRegs) (optChain : Option ChainPB)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hstack : 48 + deallocSN ≤ calleeStack) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1204#64)
      (ctx ∗ SendDropChainAt1204 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rb optChain)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  have hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl := ctx_send_code hctx
  cases optChain with
  | none =>
    exact send_drop_chain_1204_none_ok F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rb hcode
  | some pb =>
    have _hv1218 : pl.veneerAt spqrSendCoinsAtom.id 0x1218 = none :=
      hpl.no_veneers spqrSendCoinsAtom.id 0x1218
    dsimp only [SendDropChainAt1204, OptChainPBOwn]
    sym_open_inv as ⟨physAfter, slotsAfter, hsp, hsp_al, hsp_bnd, hsimd, hpa, hsa⟩
    have hsp_align : (rb0.sp - 0x1f80#64).toNat % 16 = 0 := by bv_omega
    have hsp_stack : calleeStack ≤ (rb0.sp - 0x1f80#64).toNat := by bv_omega
    rw [regs_with_sp hsp]
    refine reaches_peek_chainPb (rb0.sp - 0x1f80#64 + 0x60#64) pb (by sep_frame; exact Entails.rfl)
      fun cap restOwn hcap hrepack => ?_
    sym_steps to 0x120c
    sym_branch hbeq
    · exfalso
      have hne := ofNat64_add_k_ne_zero hcap (k := 1) (by decide) (by decide)
      simp_all
    · sym_steps to 0x1218
      refine Reaches.mono_pre
        (Entails.trans
          (by sep_frame; exact Entails.rfl :
            _ ⊢ (ptsToU64 (rb0.sp - 0x1f80#64 + 0x60#64) .full (BitVec.ofNat 64 cap) ∗ restOwn) ∗ _)
          (sepConj_mono_left _ hrepack)) ?_
      sym_call (drop_pb_chain_fixed_ok m (rb0.sp - 0x1f80#64 + 0x60#64) pb physAfter slotsAfter
        deallocSN hpl hctx hdealloc)
      rw [callee_saved_regs_eq hcs]
      have hinv1 : DropRegsInv rb0 (rb0.sp - 0x1f80#64) rb.x23 rb_ret :=
        dropRegsInv_of_cs hcs rfl rfl hsimd
      refine reaches_merge_uninit (rb0.sp - 0x1f80#64) 0x60 0x50 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      rw [show (0x60 + 0x50 : Nat) = 0xb0 from rfl]
      refine reaches_merge_uninit (rb0.sp - 0x1f80#64) 0xb0 (0x1f20 - 0xb0) (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      rw [show (0xb0 + (0x1f20 - 0xb0) : Nat) = 0x1f20 from rfl]
      refine Reaches.mono_pre ?_
        (send_epilogue_121c_ok F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rb_ret hcode)
      exact Entails.trans (by sep_perm)
        (pack_epilogue_121c pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack physAfter slotsAfter
          rb0 rb_ret ctx hinv1.1 hsp_al hsp_bnd hinv1.2.2 hpa hsa)
/-- `0x11fc` exit closure (`cmn x23, #1; b.ne 0x121c`, `0-sorry`). -/
theorem send_drop_exit_11fc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack : Nat)
    (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x11fc#64)
      (ctx ∗ SendDropExitAt11fc pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rb)
      (SendExitPost pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  dsimp only [SendDropExitAt11fc]
  split_ifs with hx23
  · dsimp only [SendDropChainAt1204]
    sym_open_inv as ⟨physAfter, slotsAfter, hsp, hsp_al, hsp_bnd, hsimd, hpa, hsa⟩
    have hregs : rb = { rb with x23 := vecNoneNicheWord } := by cases rb; simp_all
    rw [hregs]
    sym_steps to 0x1204
    sym_bind_regs rb1
    refine Reaches.mono_pre ?_
      (send_drop_chain_1204_none_ok F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rb1 hcode)
    dsimp only [SendDropChainAt1204]
    refine sepConj_mono_right ctx ?_
    refine Entails.trans ?_ (sepExists_intro _ physAfter)
    refine Entails.trans ?_ (sepExists_intro _ slotsAfter)
    exact pure_sepConj_intro_left ⟨hsp, hsp_al, hsp_bnd, hsimd, hpa, hsa⟩ (by sep_perm)
  · dsimp only [SendEpilogueAt121c]
    sym_open_inv as ⟨physAfter, slotsAfter, hsp, hsp_al, hsp_bnd, hsimd, hpa, hsa⟩
    sym_steps to 0x1200
    sym_branch hbne
    · sym_bind_regs rb1
      refine Reaches.mono_pre ?_
        (send_epilogue_121c_ok F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rb1 hcode)
      exact Entails.trans (by sep_perm)
        (pack_epilogue_121c pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack physAfter slotsAfter
          rb0 rb1 ctx hsp hsp_al hsp_bnd hsimd hpa hsa)
    · exfalso
      apply hx23
      have h0 : rb.x23 + 1#64 = 0#64 := by simp_all
      dsimp only [vecNoneNicheWord]
      bv_omega
/-! ## 3. Shared `0x11fc` Target Postcondition & Tail Dealloc Bridges (`0x11f4`, `0x1d7c`) -/
/-- Target `Reaches` postcondition at `0x11fc` after reclaiming the `0xe0`-byte `inner` slot. -/
@[expose] def InnerDropPost11fc (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (sp x23 : BitVec 64) (calleeStack physAfter slotsAfter : Nat)
    (rb0 : MachineRegs) (pc' : BitVec 64) : SepProp :=
  ⌜pc' = pl.atomAddr spqrSendCoinsAtom.id + 0x11fc#64⌝ ∗
    ∃ₛ rb1 : MachineRegs,
      ⌜DropRegsInv rb0 sp x23 rb1⌝ ∗
      regsOwn rb1 ∗
      StackBelow sp calleeStack ∗
      ptsToUninit (sp + 0x12e0#64) 0xe0 ∗
      heap physAfter slotsAfter
theorem close_at_11fc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {P : SepProp} {heap : Nat → Nat → SepProp}
    {sp x23 : BitVec 64} {calleeStack physAfter slotsAfter : Nat}
    {rb0 : MachineRegs} (ctx : SepProp) (rb1 : MachineRegs)
    (hinv : DropRegsInv rb0 sp x23 rb1)
    (hperm : P ⊢ ctx ∗ regsOwn rb1 ∗ StackBelow sp calleeStack ∗
      ptsToUninit (sp + 0x12e0#64) 0xe0 ∗ heap physAfter slotsAfter) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x11fc#64) P
      (InnerDropPost11fc pl heap sp x23 calleeStack physAfter slotsAfter rb0) := by
  refine Reaches.mono_pre (Entails.trans hperm (Entails.trans (sepConj_elim_right ctx _) ?_))
    (Reaches.refl_post onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x11fc#64)
      (InnerDropPost11fc pl heap sp x23 calleeStack physAfter slotsAfter rb0))
  dsimp only [InnerDropPost11fc]
  refine pure_sepConj_intro_left rfl ?_
  exact Entails.trans (pure_sepConj_intro_left hinv Entails.rfl)
    (sepExists_intro (fun r => ⌜DropRegsInv rb0 sp x23 r⌝ ∗ regsOwn r ∗
      StackBelow sp calleeStack ∗ ptsToUninit (sp + 0x12e0#64) 0xe0 ∗
      heap physAfter slotsAfter) rb1)
/-- Tail dealloc jump at `0x11f4..0x11fc` (`mov w2, #1; bl __rust_dealloc`), used by arm 0. -/
theorem reach_11f4_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp x23 bufPtr : BitVec 64) (cap calleeStack physAfter slotsAfter deallocSN : Nat)
    (rb0 rb : MachineRegs)
    (hpl : CliSpqrSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (_hsp_bnd : calleeStack ≤ sp.toNat)
    (hstack : deallocSN ≤ calleeStack)
    (hinv : DropRegsInv rb0 sp x23 rb)
    (hx0 : rb.x0 = bufPtr) (hbnz : bufPtr ≠ 0#64) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x11f4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
        ptsToUninit (sp + 0x12e0#64) 0xe0 ∗
        ptsToUninit bufPtr cap ∗ m.Block bufPtr cap ∗ m.Heap physAfter slotsAfter)
      (InnerDropPost11fc pl m.Heap sp x23 calleeStack physAfter slotsAfter rb0) := by
  have _hv11f8 : pl.veneerAt spqrSendCoinsAtom.id 0x11f8 = none :=
    hpl.no_veneers spqrSendCoinsAtom.id 0x11f8
  have hregs : rb = { rb with sp := sp, x0 := bufPtr } := by
    cases rb; rcases hinv with ⟨hsp, _, _⟩; simp_all
  rw [hregs]
  sym_steps to 0x11f8
  sym_call (dealloc_no_refund_ok m bufPtr cap physAfter slotsAfter deallocSN hdealloc)
  rw [callee_saved_regs_eq hcs]
  have hinv' : DropRegsInv rb0 sp x23 rb_ret :=
    dropRegsInv_of_cs hcs rfl hinv.2.1 hinv.2.2
  exact close_at_11fc ctx rb_ret hinv' (by sep_perm)
/-- Tail `Vec<Vec<u8>>` backing-buffer dealloc at `0x1d7c..0x1d90 -> 0x11f8..0x11fc`, shared by
all 6 `OptPolyDecoderPBOwn` drop arms (`x19 = bufPtr`, `x20 = BitVec.ofNat 64 cap`). -/
theorem reach_1d7c_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp x23 bufPtr : BitVec 64) (cap calleeStack physAfter slotsAfter deallocSN : Nat)
    (rb0 rb : MachineRegs)
    (hpl : CliSpqrSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (_hsp_bnd : calleeStack ≤ sp.toNat)
    (hstack : deallocSN ≤ calleeStack)
    (hcap : cap < 2 ^ 63) (hbnz : bufPtr ≠ 0#64)
    (hinv : DropRegsInv rb0 sp x23 rb)
    (hx19 : rb.x19 = bufPtr) (hx20 : rb.x20 = BitVec.ofNat 64 cap) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1d7c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
        ptsToUninit (sp + 0x12e0#64) 0xe0 ∗
        (if cap = 0 then emp else ptsToUninit bufPtr (cap * 24) ∗ m.Block bufPtr (cap * 24)) ∗
        m.Heap physAfter slotsAfter)
      (InnerDropPost11fc pl m.Heap sp x23 calleeStack physAfter slotsAfter rb0) := by
  have _hv11f8 : pl.veneerAt spqrSendCoinsAtom.id 0x11f8 = none :=
    hpl.no_veneers spqrSendCoinsAtom.id 0x11f8
  rw [regs_with_sp_x19_x20 hinv.1 hx19 hx20]
  sym_steps to 0x1d7c
  sym_branch hcbz
  · have hc0 : cap = 0 := (cap_ofNat64_eq_zero_iff hcap).mp hcbz
    subst hc0; simp only [ite_true]
    sym_bind_regs rb1
    exact close_at_11fc ctx rb1 (dropRegsInv_of_step hinv) (by sep_frame)
  · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz
    simp only [hc_ne, ite_false]
    sym_steps to 0x11f8
    sym_call (dealloc_no_refund_ok m bufPtr (cap * 24) physAfter slotsAfter deallocSN hdealloc)
    rw [callee_saved_regs_eq hcs]
    have hinv' : DropRegsInv rb0 sp x23 rb_ret :=
      dropRegsInv_of_cs hcs rfl hinv.2.1 hinv.2.2
    exact close_at_11fc ctx rb_ret hinv' (by sep_perm)
/-! ## 4. Prefix Drop (`0x18bc..0x190c`): `versionNegotiation` (`0x30` B) & `chain` (`0x50` B) -/
private theorem close_at_18fc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {P : SepProp} {heap : Nat → Nat → SepProp}
    {sp x23 x25 : BitVec 64} {calleeStack physAfter slotsAfter : Nat}
    {rb0 : MachineRegs} (ctx : SepProp) (rb1 : MachineRegs)
    (hinv : DropRegsInv rb0 sp x23 rb1 ∧ rb1.x19 = sp + 0x1260#64 ∧ rb1.x25 = x25)
    (hperm : P ⊢ ctx ∗ regsOwn rb1 ∗ StackBelow sp calleeStack ∗
      ptsToUninit (sp + 0x1260#64) 0x30 ∗ heap physAfter slotsAfter) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x18fc#64) P
      (fun pc' => ⌜pc' = pl.atomAddr spqrSendCoinsAtom.id + 0x18fc#64⌝ ∗
        ∃ₛ r : MachineRegs,
          ⌜DropRegsInv rb0 sp x23 r ∧ r.x19 = sp + 0x1260#64 ∧ r.x25 = x25⌝ ∗
          regsOwn r ∗ StackBelow sp calleeStack ∗
          ptsToUninit (sp + 0x1260#64) 0x30 ∗ heap physAfter slotsAfter) := by
  refine Reaches.mono_pre (Entails.trans hperm (Entails.trans (sepConj_elim_right ctx _) ?_))
    (Reaches.refl_post onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x18fc#64) _)
  refine pure_sepConj_intro_left rfl ?_
  exact Entails.trans (pure_sepConj_intro_left hinv Entails.rfl)
    (sepExists_intro (fun r =>
      ⌜DropRegsInv rb0 sp x23 r ∧ r.x19 = sp + 0x1260#64 ∧ r.x25 = x25⌝ ∗
      regsOwn r ∗ StackBelow sp calleeStack ∗
      ptsToUninit (sp + 0x1260#64) 0x30 ∗ heap physAfter slotsAfter) rb1)
private theorem close_at_190c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {P : SepProp} {heap : Nat → Nat → SepProp}
    {sp x23 : BitVec 64} {calleeStack physAfter slotsAfter : Nat}
    {rb0 : MachineRegs} (ctx : SepProp) (rb1 : MachineRegs)
    (hinv : DropRegsInv rb0 sp x23 rb1 ∧ rb1.x19 = sp + 0x1260#64)
    (hperm : P ⊢ ctx ∗ regsOwn rb1 ∗ StackBelow sp calleeStack ∗
      ptsToUninit (sp + 0x1260#64) 0x80 ∗ heap physAfter slotsAfter) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x190c#64) P
      (fun pc' => ⌜pc' = pl.atomAddr spqrSendCoinsAtom.id + 0x190c#64⌝ ∗
        ∃ₛ r : MachineRegs,
          ⌜DropRegsInv rb0 sp x23 r ∧ r.x19 = sp + 0x1260#64⌝ ∗
          regsOwn r ∗ StackBelow sp calleeStack ∗
          ptsToUninit (sp + 0x1260#64) 0x80 ∗ heap physAfter slotsAfter) := by
  refine Reaches.mono_pre (Entails.trans hperm (Entails.trans (sepConj_elim_right ctx _) ?_))
    (Reaches.refl_post onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x190c#64) _)
  refine pure_sepConj_intro_left rfl ?_
  exact Entails.trans (pure_sepConj_intro_left hinv Entails.rfl)
    (sepExists_intro (fun r =>
      ⌜DropRegsInv rb0 sp x23 r ∧ r.x19 = sp + 0x1260#64⌝ ∗
      regsOwn r ∗ StackBelow sp calleeStack ∗
      ptsToUninit (sp + 0x1260#64) 0x80 ∗ heap physAfter slotsAfter) rb1)
private theorem ofNat64_slt_one_false {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).slt 1#64 = false := by
  unfold BitVec.slt BitVec.toInt
  simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat]
  omega
set_option maxHeartbeats 400000 in
private theorem drop_vn_some_18dc_to_18fc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp x23 x25 : BitVec 64) (calleeStack physAfter slotsAfter deallocSN : Nat)
    (rb0 rbA : MachineRegs)
    (vn : CryptoVerification.LibsignalSpqrV1.VersionNegotiationPB)
    (hpl : CliSpqrSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (_hsp_bnd : calleeStack ≤ sp.toNat)
    (hstack : deallocSN ≤ calleeStack)
    (hinvA : DropRegsInv rb0 sp x23 rbA)
    (hx25A : rbA.x25 = x25) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x18dc#64)
      (ctx ∗ regsOwn rbA ∗ StackBelow sp calleeStack ∗
        VersionNegotiationPBOwn m.Block (sp + 0x1260#64) .full vn ∗
        m.Heap physAfter slotsAfter)
      (fun pc' => ⌜pc' = pl.atomAddr spqrSendCoinsAtom.id + 0x18fc#64⌝ ∗
        ∃ₛ r : MachineRegs,
          ⌜DropRegsInv rb0 sp x23 r ∧ r.x19 = sp + 0x1260#64 ∧ r.x25 = x25⌝ ∗
          regsOwn r ∗ StackBelow sp calleeStack ∗
          ptsToUninit (sp + 0x1260#64) 0x30 ∗ m.Heap physAfter slotsAfter) := by
  have _hv18f8 : pl.veneerAt spqrSendCoinsAtom.id 0x18f8 = none :=
    hpl.no_veneers spqrSendCoinsAtom.id 0x18f8
  rw [regs_with_sp hinvA.1]
  dsimp only [VersionNegotiationPBOwn]
  sym_open_inv as ⟨pad, hbnd30, hpad⟩
  refine reaches_forget_optChainParamsPb ((sp + 0x1260#64) + 0x18#64) vn.chainParams
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo ((sp + 0x1260#64) + 0x24#64) 4
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo ((sp + 0x1260#64) + 0x28#64) 4
    (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo ((sp + 0x1260#64) + 0x2c#64) 4
    (by sep_frame; exact Entails.rfl) hpad ?_
  refine reaches_merge_uninit_at ((sp + 0x1260#64) + 0x18#64) ((sp + 0x1260#64) + 0x24#64)
    12 4 16 (by rw [BitVec.add_assoc]; rfl) rfl (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_at ((sp + 0x1260#64) + 0x18#64) ((sp + 0x1260#64) + 0x28#64)
    16 4 20 (by rw [BitVec.add_assoc]; rfl) rfl (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_at ((sp + 0x1260#64) + 0x18#64) ((sp + 0x1260#64) + 0x2c#64)
    20 4 24 (by rw [BitVec.add_assoc]; rfl) rfl (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_open_byteVec (sp + 0x1260#64) vn.authKey
    (by sep_frame; exact Entails.rfl) fun cap bufPtr hlen hcap hbnz hbnd => ?_
  cases cap with
  | zero =>
    simp only [ite_true]
    sym_steps to 0x18fc
    sym_bind_regs rb1
    refine reaches_forget_vecHdr24 (sp + 0x1260#64) _ _ _
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (sp + 0x1260#64) 24 24 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    exact close_at_18fc ctx rb1 ⟨dropRegsInv_of_step hinvA, rfl, hx25A⟩ (by sep_frame)
  | succ cap' =>
    simp only [Nat.succ_ne_zero, ite_false]
    refine reaches_forget_ptsTo bufPtr vn.authKey.length
      (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit_at bufPtr (bufPtr + BitVec.ofNat 64 vn.authKey.length)
      vn.authKey.length (cap' + 1 - vn.authKey.length) (cap' + 1)
      rfl (by omega) (by omega) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x18ec
    sym_branch hblt
    · exfalso
      rw [ofNat64_slt_one_false (by omega) hcap] at hblt
      cases hblt
    · sym_steps to 0x18f8
      sym_call (dealloc_no_refund_ok m bufPtr (cap' + 1) physAfter slotsAfter deallocSN
        hdealloc)
      rw [callee_saved_regs_eq hcs]
      have hinv1 : DropRegsInv rb0 sp x23 rb_ret :=
        dropRegsInv_of_cs hcs rfl hinvA.2.1 hinvA.2.2
      have hx19_1 : rb_ret.x19 = sp + 0x1260#64 := by
        rw [← callee_saved_regs_eq hcs]
      have hx25_1 : rb_ret.x25 = x25 := by
        rw [← callee_saved_regs_eq hcs]; exact hx25A
      refine reaches_forget_vecHdr24 (sp + 0x1260#64) _ _ _
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (sp + 0x1260#64) 24 24 (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      exact close_at_18fc ctx rb_ret ⟨hinv1, hx19_1, hx25_1⟩ (by sep_perm)
set_option maxHeartbeats 300000 in
/-- Executes `0x18bc..0x18fc`: skips `0x18cc..0x18d8` and drops `optVn` at `sp + 0x1260..0x1290`. -/
theorem drop_vn_18bc_to_18fc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp : BitVec 64) (calleeStack physAfter slotsAfter deallocSN : Nat)
    (rb0 rb : MachineRegs)
    (optVn : Option CryptoVerification.LibsignalSpqrV1.VersionNegotiationPB)
    (hpl : CliSpqrSendPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (hsp_bnd : calleeStack ≤ sp.toNat)
    (hstack : deallocSN ≤ calleeStack)
    (hinv : DropRegsInv rb0 sp rb.x23 rb)
    (hx21_19 : rb.x21 = vecNoneNicheWord ∨ rb.x19 = 0#64) :
    ReachesAt onExit
      (pl.atomAddr spqrSendCoinsAtom.id + 0x18bc#64)
      (pl.atomAddr spqrSendCoinsAtom.id + 0x18fc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x1260#64) .full optVn ∗
        m.Heap physAfter slotsAfter)
      (∃ₛ rb1 : MachineRegs,
        ⌜DropRegsInv rb0 sp rb.x23 rb1 ∧ rb1.x19 = sp + 0x1260#64 ∧ rb1.x25 = rb.x25⌝ ∗
        regsOwn rb1 ∗ StackBelow sp calleeStack ∗
        ptsToUninit (sp + 0x1260#64) 0x30 ∗
        m.Heap physAfter slotsAfter) := by
  unfold ReachesAt
  rw [regs_with_sp hinv.1]
  sym_steps to 0x18c8
  sym_branch htbz
  · cases optVn with
    | none =>
      dsimp only [OptVersionNegotiationPBOwn]
      refine reaches_open_niche (sp + 0x1260#64) vecNoneNicheWord 40
        (by sep_frame; exact Entails.rfl) fun tail htail => ?_
      sym_steps to 0x18fc
      sym_bind_regs rb1
      refine reaches_forget_niche_tail (sp + 0x1260#64) vecNoneNicheWord 0x30
        (by sep_frame; exact Entails.rfl) (by omega) (by decide) ?_
      exact close_at_18fc ctx rb1 ⟨dropRegsInv_of_step hinv, rfl, rfl⟩ (by sep_perm)
    | some vn =>
      sym_bind_regs rbCur
      exact drop_vn_some_18dc_to_18fc_ok m sp rb.x23 rb.x25 calleeStack physAfter slotsAfter
        deallocSN rb0 rbCur vn hpl hcode hdealloc hsp_al hsp_bnd hstack
        (dropRegsInv_of_step hinv) rfl
  · exfalso
    rcases hx21_19 with hx21 | hx19
    · rw [hx21] at htbz; dsimp only [vecNoneNicheWord] at htbz; simp at htbz
    · rw [hx19] at htbz
      cases _ : decide (18446744073709551614 ≤ (rb.x21 - 1#64).toNat) <;>
        simp_all
set_option maxHeartbeats 400000 in
/-- Executes `0x18fc..0x190c`: drops `optChain` at `sp + 0x1290..0x12e0` and merges `0x80` B. -/
theorem drop_chain_18fc_to_190c_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp x23 : BitVec 64) (calleeStack physAfter slotsAfter deallocSN : Nat)
    (rb0 rbB : MachineRegs)
    (optChain : Option ChainPB)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (_hsp_bnd : calleeStack ≤ sp.toNat)
    (hstack : 48 + deallocSN ≤ calleeStack)
    (hinvB : DropRegsInv rb0 sp x23 rbB)
    (hx19B : rbB.x19 = sp + 0x1260#64)
    (hx25 : rbB.x25 = vecNoneNicheWord ↔ optChain = none) :
    ReachesAt onExit
      (pl.atomAddr spqrSendCoinsAtom.id + 0x18fc#64)
      (pl.atomAddr spqrSendCoinsAtom.id + 0x190c#64)
      (ctx ∗ regsOwn rbB ∗ StackBelow sp calleeStack ∗
        ptsToUninit (sp + 0x1260#64) 0x30 ∗
        OptChainPBOwn m.Block ((sp + 0x1260#64) + 0x30#64) .full optChain ∗
        m.Heap physAfter slotsAfter)
      (∃ₛ rb1 : MachineRegs,
        ⌜DropRegsInv rb0 sp x23 rb1 ∧ rb1.x19 = sp + 0x1260#64⌝ ∗
        regsOwn rb1 ∗ StackBelow sp calleeStack ∗
        ptsToUninit (sp + 0x1260#64) 0x80 ∗
        m.Heap physAfter slotsAfter) := by
  unfold ReachesAt
  have hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl := ctx_send_code hctx
  have _hv1908 : pl.veneerAt spqrSendCoinsAtom.id 0x1908 = none :=
    hpl.no_veneers spqrSendCoinsAtom.id 0x1908
  rw [show (sp + 0x1260#64) + 0x30#64 = sp + 0x1290#64 by rw [BitVec.add_assoc]; rfl]
  cases optChain with
  | none =>
    have hx25_eq : rbB.x25 = vecNoneNicheWord := hx25.mpr rfl
    have hregs : rbB = { rbB with sp := sp, x19 := sp + 0x1260#64, x25 := vecNoneNicheWord } := by
      cases rbB; rcases hinvB with ⟨hspB, _, _⟩; simp_all
    rw [hregs]
    dsimp only [OptChainPBOwn]
    refine reaches_open_niche (sp + 0x1290#64) vecNoneNicheWord 72
      (by sep_frame; exact Entails.rfl) fun tail htail => ?_
    sym_steps to 0x190c
    sym_bind_regs rb1
    refine reaches_forget_niche_tail (sp + 0x1290#64) vecNoneNicheWord 0x50
      (by sep_frame; exact Entails.rfl) (by omega) (by decide) ?_
    refine reaches_merge_uninit_at (sp + 0x1260#64) (sp + 0x1290#64) 0x30 0x50 0x80
      (by rw [BitVec.add_assoc]; rfl) rfl (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    exact close_at_190c ctx rb1
      ⟨⟨rfl, hinvB.2.1, simdCalleeSaved_of_simd_eq hinvB.2.2⟩, rfl⟩ (by sep_perm)
  | some cPb =>
    have hx25_ne : rbB.x25 ≠ vecNoneNicheWord := fun h => by cases hx25.mp h
    rw [regs_with_sp_x19 hinvB.1 hx19B]
    dsimp only [OptChainPBOwn]
    sym_steps to 0x1900
    sym_branch hbeq
    · exfalso
      apply hx25_ne
      have h0 : rbB.x25 + 1#64 = 0#64 := by simp_all
      dsimp only [vecNoneNicheWord]; bv_omega
    · sym_steps to 0x1908
      sym_call (drop_pb_chain_fixed_ok m (sp + 0x1290#64) cPb physAfter slotsAfter
        deallocSN hpl hctx hdealloc)
      rw [callee_saved_regs_eq hcs]
      have hinv1 : DropRegsInv rb0 sp x23 rb_ret :=
        dropRegsInv_of_cs hcs rfl hinvB.2.1 (simdCalleeSaved_of_simd_eq hinvB.2.2)
      have hx19_1 : rb_ret.x19 = sp + 0x1260#64 := by rw [← callee_saved_regs_eq hcs]
      refine reaches_merge_uninit_at (sp + 0x1260#64) (sp + 0x1290#64) 0x30 0x50 0x80
        (by rw [BitVec.add_assoc]; rfl) rfl (by decide)
        (by sep_frame; exact Entails.rfl) ?_
      exact close_at_190c ctx rb_ret ⟨hinv1, hx19_1⟩ (by sep_perm)
end LibsignalBinary.Proofs.Cli.SpqrSendStateDropBase
