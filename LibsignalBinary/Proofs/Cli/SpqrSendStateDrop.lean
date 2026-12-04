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
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateDropBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf
import LibsignalBinary.Proofs.Cli.SpqrSendDropPb
import LibsignalBinary.Proofs.Cli.SpqrSendStateDropDec
import LibsignalBinary.Proofs.Cli.SpqrSendStateDropDecB
import LibsignalBinary.Proofs.Cli.SpqrSendStateDropArms
import LibsignalBinary.Proofs.Cli.SpqrSendStateDropArmsB
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom

/-!
# Cut-Point Closure Proofs (`0x1204`, `0x11fc`, `0x18bc`) (`Cli.SpqrSendStateDrop`)

Top-level cut-point closure theorems `send_drop_chain_1204_ok`, `send_drop_exit_11fc_ok`, and
`send_drop_state_18bc_ok` for `spqrSendCoinsAtom` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendStateDrop

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  CodeAtomLoaded RODataAtomLoaded
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt
  pers_dup sepConj_assoc sepConj_mono_right
  sepExists_intro sepExists_sepConj_left pure_sepConj_intro_left
)
open Carbon.ABI.Rust (symBrTableUnitTac)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem ChainPB PqRatchetState V1State spqrDeps spqrHkdfWith send
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  spqrSendCoinsAtom spqrSendCoinsJtAtom
  CliSpqrSendPlacement CliSpqrSendLoadedCtx roDataAtomLoaded_ptsTo_bounds
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (OptChainPBOwn OptVersionNegotiationPBOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  nicheMinus2Word nicheMinus3Word OptPolyEncoderPBOwn OptPolyDecoderPBOwn
  OptUnchunkedHeaderSentPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedCt1SentPBOwn
  ChunkedKeysUnsampledPBOwn ChunkedKeysSampledPBOwn ChunkedHeaderSentPBOwn
  ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn ChunkedNoHeaderReceivedPBOwn
  ChunkedHeaderReceivedPBOwn ChunkedCt1SampledPBOwn ChunkedEkReceivedCt1SampledPBOwn
  ChunkedCt1AcknowledgedPBOwn ChunkedCt2SampledPBOwn
  V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn SendResultOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad spqrSendTapeAfter)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  spqrSendNextPtrAfter CliSpqrSendBudgets CliSpqrSendExtDeps
)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (
  SavedCalleeRegsOwn SendExitPost SendEpilogueAt121c SendDropChainAt1204
  SendDropExitAt11fc ChainSlotAt0x60 SendDropStateAt18bc
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  DeallocOk dropGlueFixedSpec_frameX16 dropGlueFixedSpec_frameX30
  callee_saved_regs_eq regs_with_sp regs_with_sp_x19
  patchCsRegs cs_patched join_cs reaches_join_pc reaches_congr_pc
  reaches_bind_framed reaches_forget_ptsTo reaches_forget_u64
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropLeaf (
  reaches_open_niche reaches_forget_niche_tail
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropPb (
  drop_opt_pb_ct1_sent_fixed_ok drop_opt_pb_poly_encoder_fixed_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateDropBase (
  ctx_send_code ctx_send_jt DropRegsInv dropRegsInv_of_step dropRegsInv_of_cs
  ct1Sampled_add3_lt_2_false ct1Sampled_xor_lt_11_false reaches_peek_optCt1SentPb
  reaches_merge_uninit_at InnerDropPost11fc close_at_11fc
  drop_vn_18bc_to_18fc_ok drop_chain_18fc_to_190c_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateDropDec (merge_dec_mid merge_dec_end)
open LibsignalBinary.Proofs.Cli.SpqrSendStateDropDecB (
  finish_opt_poly_dec_1af4 finish_opt_poly_dec_1bf4
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateDropArms (
  OptUc2VecAuthOwn finish_arm_194c finish_arm_1a3c finish_arm_1b38 finish_arm_1ce8
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateDropArmsB (
  finish_arm_1c38 finish_arm_1c6c finish_arm_1d94 finish_arm_1de0
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  checkSubCodeAtom shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne reaches_with_subAtom
)

attribute [local irreducible] CliSpqrSendLoadedCtx
set_option maxRecDepth 100000

export LibsignalBinary.Proofs.Cli.SpqrSendStateDropBase (
  send_drop_chain_1204_none_ok send_drop_chain_1204_ok send_drop_exit_11fc_ok
)

attribute [local simp]
  dropGlueFixedSpec_frameX16 dropGlueFixedSpec_frameX30

attribute [local irreducible]
  RustVecU8Own OptPolyEncoderPBOwn OptPolyDecoderPBOwn OptUnchunkedCt1SentPBOwn

/-! ## 1. `DeallocOk` Bridge, `OptUc2VecAuthOwn` Adapters, & Jump-Table Helpers -/

/-- Extracts `DeallocOk pl ctx m m.freeStackNeed` from `CliSpqrSendExtDeps`. -/
theorem deallocOk_of_deps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    (m : MallocngIface onExit pl) (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx) :
    DeallocOk pl ctx m m.freeStackNeed :=
  fun p req pa sa => deps.runtime.rust_dealloc_block_ok m p req pa sa hrt_ctx hm_ctx

/-- `CliSpqrSendExtDeps` wrapper for `send_drop_chain_1204_ok`. -/
theorem send_drop_chain_1204_deps_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    (m : MallocngIface onExit pl) (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack : Nat)
    (rb0 rb : MachineRegs) (optChain : Option ChainPB)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (hstack : 48 + m.freeStackNeed ≤ calleeStack) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1204#64)
      (ctx ∗ SendDropChainAt1204 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rb optChain)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) :=
  send_drop_chain_1204_ok F K m sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape
    physAvail slotsAvail physNeed slotsNeed calleeStack m.freeStackNeed rb0 rb optChain
    hpl hctx (deallocOk_of_deps m deps hrt_ctx hm_ctx) hstack

private theorem optHeaderSent_eq_uc2 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (opt : Option V1State.Unchunked.HeaderSent) :
    OptUnchunkedHeaderSentPBOwn block ptr .full opt =
      OptUc2VecAuthOwn block ptr (opt.map fun u => (u.ek, u.dk, u.auth, u.epoch)) := by
  cases opt <;> rfl

private theorem optEkSentCt1Received_eq_uc2 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (opt : Option V1State.Unchunked.EkSentCt1Received) :
    OptUnchunkedEkSentCt1ReceivedPBOwn block ptr .full opt =
      OptUc2VecAuthOwn block ptr (opt.map fun u => (u.dk, u.ct1, u.auth, u.epoch)) := by
  cases opt <;> rfl

private theorem reaches_with_jt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} {ctx state : SepProp} [SepPersistent ctx]
    {post : BitVec 64 → SepProp}
    (hsplit : state ⊢ ctx ∗ state) (hro : ctx ⊢ RODataAtomLoaded spqrSendCoinsJtAtom pl)
    (hk : (pl.atomAddr spqrSendCoinsJtAtom.id).toNat % Nat.max spqrSendCoinsJtAtom.align 1 = 0 →
      (pl.atomAddr spqrSendCoinsJtAtom.id).toNat + spqrSendCoinsJtAtom.size ≤ 2 ^ 48 →
      Reaches onExit pc
        (ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ∗ state)
        post) :
    Reaches onExit pc state post := by
  have hout := Entails.trans hro (roDataAtomLoaded_ptsTo_bounds rfl (by decide))
  refine Reaches.mono_pre
    (Entails.trans hsplit (Entails.trans (Carbon.sepConj_mono_left state hout)
      (by rw [sepConj_assoc]; exact Entails.rfl))) ?_
  exact Reaches.pure_left fun h => hk h.1 h.2

private theorem reaches_drop_jt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} {P Rest : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢
      ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ∗ Rest)
    (hk : Reaches onExit pc Rest post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hpull (Carbon.sepConj_elim_right _ _)) hk

set_option hygiene false in
local macro "drop_jt_now" : tactic =>
  `(tactic| refine reaches_drop_jt
    (by generalize ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded
          spqrSendCoinsJtAtom.bytes = jtProp
        sep_frame; try exact Entails.rfl) ?_)

private def dropSub190cAtom : Carbon.ObjLink.CodeAtom :=
  { id := { unit := "__spqr_send_drop_sub", idx := 0x190c }, align := 4,
    bytes := [0xe8#8, 0x73#8, 0x49#8, 0xf9#8, 0x09#8, 0x0d#8, 0x00#8, 0x91#8, 0x3f#8, 0x09#8, 0x00#8, 0xf1#8, 0x23#8, 0xc7#8, 0xff#8, 0x54#8,
      0x08#8, 0x01#8, 0x41#8, 0xd2#8, 0xe9#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x2d#8, 0x00#8, 0xf1#8, 0x08#8, 0x31#8, 0x89#8, 0x9a#8,
      0x1f#8, 0x25#8, 0x00#8, 0xf1#8, 0x28#8, 0x23#8, 0x00#8, 0x54#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8,
      0x8a#8, 0x00#8, 0x00#8, 0x10#8, 0x2b#8, 0x79#8, 0x68#8, 0x78#8, 0x4a#8, 0x09#8, 0x0b#8, 0x8b#8, 0x40#8, 0x01#8, 0x1f#8, 0xd6#8],
    relocs := [{ offset := 0x28, kind := .adrpHi21, target := .atom spqrSendCoinsJtAtom.id 0, addend := 44 },
      { offset := 0x2c, kind := .addLo12, target := .atom spqrSendCoinsJtAtom.id 0, addend := 44 }] }

private theorem dropSub190cAtom_ok :
    checkSubCodeAtom spqrSendCoinsAtom dropSub190cAtom 0x190c = true := by decide

private theorem reaches_exit_dropSub190c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {P Rest : SepProp} {pcSub : BitVec 64} (targetOff : BitVec 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ CodeAtomLoaded dropSub190cAtom
      (shiftAtomPl pl spqrSendCoinsAtom.id dropSub190cAtom.id 0x190c) ∗ Rest)
    (hpc : pcSub = pl.atomAddr spqrSendCoinsAtom.id + targetOff)
    (hk : Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + targetOff) Rest post) :
    Reaches onExit pcSub P post := by
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hperm (Carbon.sepConj_elim_right _ _)) hk

set_option hygiene false in
local macro "mk_step_jt" thmName:ident "," tagWord:term "," armOff:num : command =>
  `(command|
    set_option maxHeartbeats 400000 in
    private theorem $thmName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx P Rest : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
        (sp x23 : BitVec 64) (rb0 rbC : MachineRegs)
        (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
        (hjt : ctx ⊢ RODataAtomLoaded spqrSendCoinsJtAtom pl)
        (hsp_al : sp.toNat % 16 = 0) (hinvC : DropRegsInv rb0 sp x23 rbC)
        (hperm : P ⊢ ctx ∗ (regsOwn rbC ∗ ptsToU64 (sp + 0x12e0#64) .full $tagWord ∗ Rest))
        (hcont : ∀ rbArm : MachineRegs, DropRegsInv rb0 sp x23 rbArm →
          Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + BitVec.ofNat 64 $armOff)
            (ctx ∗ regsOwn rbArm ∗ ptsToUninit (sp + 0x12e0#64) 8 ∗ Rest) post) :
        Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x190c#64) P post := by
      refine Reaches.mono_pre hperm ?_; rw [regs_with_sp hinvC.1]
      refine reaches_with_subAtom dropSub190cAtom 0x190c 0 hcode dropSub190cAtom_ok rfl fun _ => ?_
      refine reaches_with_jt (pl := shiftAtomPl pl spqrSendCoinsAtom.id dropSub190cAtom.id 0x190c)
        (by generalize CodeAtomLoaded dropSub190cAtom _ = subC
            (conv_lhs => rw [← sepConj_assoc, Carbon.sepConj_comm subC ctx, pers_dup ctx]); sep_perm) hjt fun _ _ => ?_
      sym_steps to 0x34; sym_br_table; sym_bind_regs rbArm
      refine reaches_drop_jt (pl := shiftAtomPl pl spqrSendCoinsAtom.id dropSub190cAtom.id 0x190c)
        (by generalize ptsTo ((shiftAtomPl pl spqrSendCoinsAtom.id dropSub190cAtom.id 0x190c).atomAddr
              spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes = jtP; sep_frame; exact Entails.rfl) ?_
      refine reaches_exit_dropSub190c (BitVec.ofNat 64 $armOff)
        (by generalize CodeAtomLoaded dropSub190cAtom _ = subC; sep_frame; exact Entails.rfl)
        (by rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc]; rfl) ?_
      refine reaches_forget_u64 (sp + 0x12e0#64) $tagWord (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by sep_perm) (hcont rbArm (dropRegsInv_of_step hinvC)))

mk_step_jt step_jt_0, 0x8000000000000000#64, 0x1c38
mk_step_jt step_jt_1, 0x8000000000000001#64, 0x194c
mk_step_jt step_jt_2, 0x8000000000000002#64, 0x1b38
mk_step_jt step_jt_3, 0x8000000000000003#64, 0x194c
mk_step_jt step_jt_4, 0x8000000000000004#64, 0x1a3c
mk_step_jt step_jt_5, 0x8000000000000005#64, 0x1c6c
mk_step_jt step_jt_6, 0x8000000000000006#64, 0x1ce8
mk_step_jt step_jt_8, 0x8000000000000008#64, 0x1de0
mk_step_jt step_jt_9, 0x8000000000000009#64, 0x1ae4

set_option hygiene false in
local macro "use_step_jt" jtThm:ident "," tailOff:num "," tailAddr:term "," tailLen:num : tactic =>
  `(tactic| (
    sym_open_inv as ⟨tail, _hbndE0, htail⟩
    have haPayload : (sp + 0x12e0#64) + 8#64 = sp + 0x12e8#64 := by rw [BitVec.add_assoc]; rfl
    have haTail : (sp + 0x12e0#64) + BitVec.ofNat 64 $tailOff = $tailAddr := by
      rw [BitVec.add_assoc]; rfl
    rw [haPayload, haTail]
    refine $jtThm sp x23 rb0 rbC hcode hjt hsp_al hinvC
      (sepConj_mono_right ctx (by sep_frame; exact Entails.rfl)) fun rbArm hinvArm => ?_
    refine reaches_forget_ptsTo $tailAddr $tailLen (by sep_frame; exact Entails.rfl) htail ?_))

/-! ## 2. `0x190c..0x11fc` Dispatch Over `OptPqRatchetInnerPBOwn` (`0xe0` B) -/

set_option maxHeartbeats 400000 in
private theorem drop_niche_minus3_190c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp x23 : BitVec 64) (calleeStack physAfter slotsAfter : Nat) (rb0 rbC : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hsp_al : sp.toNat % 16 = 0) (hinvC : DropRegsInv rb0 sp x23 rbC) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x190c#64)
      (ctx ∗ regsOwn rbC ∗ StackBelow sp calleeStack ∗
        OptPqRatchetInnerPBOwn m.Block (sp + 0x12e0#64) .full none ∗ m.Heap physAfter slotsAfter)
      (InnerDropPost11fc pl m.Heap sp x23 calleeStack physAfter slotsAfter rb0) := by
  rw [regs_with_sp hinvC.1]; dsimp only [OptPqRatchetInnerPBOwn]
  refine reaches_open_niche (sp + 0x12e0#64) nicheMinus3Word 216
    (by sep_frame; exact Entails.rfl) fun _ _ => ?_
  refine Reaches.mono_pre (by generalize ctx = c; sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) ?_
  refine reaches_with_subAtom dropSub190cAtom 0x190c 0 hcode dropSub190cAtom_ok rfl fun _ => ?_
  dsimp only [nicheMinus3Word]; sym_steps to 0x0c; sym_branch _hbr
  sym_bind_regs rb1
  refine reaches_exit_dropSub190c 0x11fc#64
    (by generalize CodeAtomLoaded dropSub190cAtom _ = subC; sep_frame; exact Entails.rfl)
    (by rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl) ?_
  refine reaches_forget_niche_tail (sp + 0x12e0#64) nicheMinus3Word 0xe0
    (by sep_frame; exact Entails.rfl) (by omega) (by decide) ?_
  exact close_at_11fc ctx rb1 (dropRegsInv_of_step hinvC) (by sep_perm)

set_option maxHeartbeats 400000 in
private theorem drop_niche_minus2_190c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp x23 : BitVec 64) (calleeStack physAfter slotsAfter : Nat) (rb0 rbC : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hsp_al : sp.toNat % 16 = 0) (hinvC : DropRegsInv rb0 sp x23 rbC) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x190c#64)
      (ctx ∗ regsOwn rbC ∗ StackBelow sp calleeStack ∗
        V1StatePBOwn m.Block (sp + 0x12e0#64) .full ⟨none⟩ ∗ m.Heap physAfter slotsAfter)
      (InnerDropPost11fc pl m.Heap sp x23 calleeStack physAfter slotsAfter rb0) := by
  rw [regs_with_sp hinvC.1]; dsimp only [V1StatePBOwn]
  refine reaches_open_niche (sp + 0x12e0#64) nicheMinus2Word 216
    (by sep_frame; exact Entails.rfl) fun _ _ => ?_
  refine Reaches.mono_pre (by generalize ctx = c; sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) ?_
  refine reaches_with_subAtom dropSub190cAtom 0x190c 0 hcode dropSub190cAtom_ok rfl fun _ => ?_
  dsimp only [nicheMinus2Word]; sym_steps to 0x0c; sym_branch _hbr
  sym_bind_regs rb1
  refine reaches_exit_dropSub190c 0x11fc#64
    (by generalize CodeAtomLoaded dropSub190cAtom _ = subC; sep_frame; exact Entails.rfl)
    (by rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl) ?_
  refine reaches_forget_niche_tail (sp + 0x12e0#64) nicheMinus2Word 0xe0
    (by sep_frame; exact Entails.rfl) (by omega) (by decide) ?_
  exact close_at_11fc ctx rb1 (dropRegsInv_of_step hinvC) (by sep_perm)

set_option maxHeartbeats 400000 in
private theorem drop_ct1Sampled_1bdc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp x23 : BitVec 64) (calleeStack physAfter slotsAfter deallocSN : Nat)
    (rb0 rbC rbTop rbJoin : MachineRegs) (v : V1State.Chunked.Ct1Sampled)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (hsp_bnd : calleeStack ≤ sp.toNat)
    (hstack : 64 + deallocSN ≤ calleeStack) (hinvC : DropRegsInv rb0 sp x23 rbC)
    (hrbTop : rbTop = { rbC with sp := sp, x19 := sp + 0x1260#64 })
    (hcsJoin : CalleeSavedPreserved rbTop rbJoin) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1bdc#64)
      (regsOwn rbJoin ∗
        (OptUnchunkedCt1SentPBOwn m.Block (sp + 0x12e0#64) .full v.uc ∗
          ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ∗
          ctx ∗ StackBelow sp calleeStack ∗
          (OptPolyEncoderPBOwn m.Block (sp + 0x1360#64) .full v.sendingCt1 ∗
            OptPolyDecoderPBOwn m.Block (sp + 0x1398#64) .full v.receivingEk) ∗
          m.Heap physAfter slotsAfter))
      (InnerDropPost11fc pl m.Heap sp x23 calleeStack physAfter slotsAfter rb0) := by
  have _hv1be0 : pl.veneerAt spqrSendCoinsAtom.id 0x1be0 = none :=
    hpl.no_veneers spqrSendCoinsAtom.id 0x1be0
  have _hv1bf0 : pl.veneerAt spqrSendCoinsAtom.id 0x1bf0 = none :=
    hpl.no_veneers spqrSendCoinsAtom.id 0x1bf0
  subst hrbTop
  have hinvJ : DropRegsInv rb0 sp x23 rbJoin := dropRegsInv_of_cs hcsJoin rfl hinvC.2.1 hinvC.2.2
  rw [← callee_saved_regs_eq hcsJoin]; clear hcsJoin
  drop_jt_now
  sym_steps to 0x1be0
  sym_call (drop_opt_pb_ct1_sent_fixed_ok m (sp + 0x12e0#64) v.uc physAfter slotsAfter
    deallocSN hpl hctx hdealloc)
  rw [callee_saved_regs_eq hcs]
  have hinv1 : DropRegsInv rb0 sp x23 rb_ret :=
    dropRegsInv_of_cs hcs rfl hinvC.2.1 hinvJ.2.2 (by rcases rbJoin with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟩⟩; rfl)
  have hx19_1 : rb_ret.x19 = sp + 0x1260#64 := by simpa using hcs.x19_eq
  rw [regs_with_sp_x19 hinv1.1 hx19_1]
  sym_steps to 0x1bf0
  sym_call (drop_opt_pb_poly_encoder_fixed_ok m (sp + 0x1360#64) v.sendingCt1
    physAfter slotsAfter deallocSN hpl hctx hdealloc)
  rw [callee_saved_regs_eq hcs]
  have hinv2 : DropRegsInv rb0 sp x23 rb_ret :=
    dropRegsInv_of_cs hcs rfl hinv1.2.1 hinv1.2.2
  refine reaches_merge_uninit_at (sp + 0x12e0#64) (sp + 0x1360#64) 0x80 0x38 0xb8
    (by rw [BitVec.add_assoc]; rfl) rfl (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm)
    (finish_opt_poly_dec_1bf4 m sp x23 calleeStack physAfter slotsAfter deallocSN
      rb0 rb_ret v.receivingEk hpl hcode hdealloc hsp_al hsp_bnd (by omega) hinv2
      (merge_dec_end sp))

set_option maxHeartbeats 400000 in
private theorem drop_ct1Sampled_190c_cap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx restOwn Q Frame : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (sp : BitVec 64) (cap : Nat) (rbTop : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl)
    (hsp_al : sp.toNat % 16 = 0) (hcap : cap < 2 ^ 63)
    (_halJt : (pl.atomAddr spqrSendCoinsJtAtom.id).toNat % Nat.max spqrSendCoinsJtAtom.align 1 = 0)
    (_h48Jt : (pl.atomAddr spqrSendCoinsJtAtom.id).toNat + spqrSendCoinsJtAtom.size ≤ 2 ^ 48)
    (hrbTop : rbTop = { rbTop with sp := sp, x19 := sp + 0x1260#64 })
    (hrepack : ptsToU64 (sp + 0x12e0#64) .full (BitVec.ofNat 64 cap) ∗ restOwn ⊢ Q)
    (hnext : ∀ rbNext : MachineRegs, CalleeSavedPreserved rbTop rbNext →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1bdc#64)
        (regsOwn rbNext ∗ (Q ∗
          ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ∗
          ctx ∗ Frame)) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x190c#64)
      (ptsToU64 (sp + 0x12e0#64) .full (BitVec.ofNat 64 cap) ∗ restOwn ∗
        ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) .discarded spqrSendCoinsJtAtom.bytes ∗
        ctx ∗ regsOwn rbTop ∗ Frame) post := by
  rw [hrbTop, ← shiftAtomPl_atomAddr_ne pl spqrSendCoinsAtom.id dropSub190cAtom.id spqrSendCoinsJtAtom.id 0x190c]
  rw [← shiftAtomPl_atomAddr_ne pl spqrSendCoinsAtom.id dropSub190cAtom.id spqrSendCoinsJtAtom.id 0x190c] at _halJt _h48Jt
  refine Reaches.mono_pre (by generalize ctx = c; sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) ?_
  refine reaches_with_subAtom dropSub190cAtom 0x190c 0 hcode dropSub190cAtom_ok rfl fun _ => ?_
  sym_steps to 0x0c; sym_branch hblo
  · exfalso; simp only [ct1Sampled_add3_lt_2_false (Or.inr ⟨cap, hcap, rfl⟩)] at hblo; cases hblo
  · sym_steps to 0x20
    have h2 : decide ((BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64) < 0xb#64) = false := by
      simpa [BitVec.ult, BitVec.lt_def] using ct1Sampled_xor_lt_11_false (Or.inr ⟨cap, hcap, rfl⟩)
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    sym_steps to 0x34; sym_br_table; sym_bind_regs _rb7b
    refine reaches_exit_dropSub190c 0x1bdc#64
      (by generalize CodeAtomLoaded dropSub190cAtom _ = subC; sep_frame; exact Entails.rfl)
      (by rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc]; rfl) ?_
    rw [shiftAtomPl_atomAddr_ne pl spqrSendCoinsAtom.id dropSub190cAtom.id spqrSendCoinsJtAtom.id 0x190c]
    refine Reaches.mono_pre
      (Entails.trans (by sep_frame; try exact Entails.rfl :
        _ ⊢ (ptsToU64 (sp + 0x12e0#64) .full (BitVec.ofNat 64 cap) ∗ restOwn) ∗ _)
        (Carbon.sepConj_mono_left _ hrepack)) ?_
    exact join_cs (by sep_frame)
      (by rw [hrbTop]; dsimp only [_rb7b]; constructor <;> rfl) hnext

set_option maxHeartbeats 400000 in
private theorem drop_ct1Sampled_190c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp x23 : BitVec 64) (calleeStack physAfter slotsAfter deallocSN : Nat)
    (rb0 rbC : MachineRegs) (v : V1State.Chunked.Ct1Sampled)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (hsp_bnd : calleeStack ≤ sp.toNat)
    (hstack : 64 + deallocSN ≤ calleeStack) (hinvC : DropRegsInv rb0 sp x23 rbC)
    (hx19C : rbC.x19 = sp + 0x1260#64) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x190c#64)
      (ctx ∗ regsOwn rbC ∗ StackBelow sp calleeStack ∗
        ChunkedCt1SampledPBOwn m.Block (sp + 0x12e0#64) .full v ∗ m.Heap physAfter slotsAfter)
      (InnerDropPost11fc pl m.Heap sp x23 calleeStack physAfter slotsAfter rb0) := by
  have hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl := ctx_send_code hctx
  have hjt : ctx ⊢ RODataAtomLoaded spqrSendCoinsJtAtom pl := ctx_send_jt hctx
  rw [regs_with_sp_x19 hinvC.1 hx19C]
  dsimp only [ChunkedCt1SampledPBOwn]; sym_open_inv as ⟨_hbndE0⟩
  have ha1360 : (sp + 0x12e0#64) + 0x80#64 = sp + 0x1360#64 := by rw [BitVec.add_assoc]; rfl
  have ha1398 : (sp + 0x12e0#64) + 0xb8#64 = sp + 0x1398#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1360, ha1398]
  let rbTop : MachineRegs := { rbC with sp := sp, x19 := sp + 0x1260#64 }
  refine reaches_with_jt
    (by (conv_lhs => rw [pers_dup ctx]); rw [sepConj_assoc]; exact Entails.rfl)
    hjt fun _halJt _h48Jt => ?_
  refine reaches_peek_optCt1SentPb (sp + 0x12e0#64) v.uc (by sep_frame; exact Entails.rfl)
    fun w restOwn hw hrepack => ?_
  refine reaches_join_pc (pl.atomAddr spqrSendCoinsAtom.id + 0x1bdc#64) rbTop
    (fun hnext => ?_)
    (fun rbJoin hcsJoin => drop_ct1Sampled_1bdc m sp x23 calleeStack physAfter slotsAfter
      deallocSN rb0 rbC rbTop rbJoin v hpl hctx hcode hdealloc hsp_al hsp_bnd hstack
      hinvC rfl hcsJoin)
  rcases hw with rfl | ⟨cap, hcap, rfl⟩
  · rw [← shiftAtomPl_atomAddr_ne pl spqrSendCoinsAtom.id dropSub190cAtom.id spqrSendCoinsJtAtom.id 0x190c]
    have _halJt' := _halJt; have _h48Jt' := _h48Jt
    rw [← shiftAtomPl_atomAddr_ne pl spqrSendCoinsAtom.id dropSub190cAtom.id spqrSendCoinsJtAtom.id 0x190c] at _halJt' _h48Jt'
    refine Reaches.mono_pre (by generalize ctx = c; sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) ?_
    refine reaches_with_subAtom dropSub190cAtom 0x190c 0 hcode dropSub190cAtom_ok rfl fun _ => ?_
    dsimp only [vecNoneNicheWord]; sym_steps to 0x34; sym_br_table; sym_bind_regs _rb7a
    refine reaches_exit_dropSub190c 0x1bdc#64
      (by generalize CodeAtomLoaded dropSub190cAtom _ = subC; sep_frame; exact Entails.rfl)
      (by rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc]; rfl) ?_
    rw [shiftAtomPl_atomAddr_ne pl spqrSendCoinsAtom.id dropSub190cAtom.id spqrSendCoinsJtAtom.id 0x190c]
    refine Reaches.mono_pre
      (Entails.trans (by sep_frame; try exact Entails.rfl :
        _ ⊢ (ptsToU64 (sp + 0x12e0#64) .full vecNoneNicheWord ∗ restOwn) ∗ _)
        (Carbon.sepConj_mono_left _ hrepack)) ?_
    exact join_cs (by sep_frame)
      (by dsimp only [rbTop]; constructor <;> rfl) hnext
  · exact Reaches.mono_pre (by sep_perm)
      (drop_ct1Sampled_190c_cap sp cap rbTop hcode hsp_al hcap _halJt _h48Jt rfl hrepack hnext)

set_option maxHeartbeats 400000 in
private theorem drop_ct2Sampled_190c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp x23 : BitVec 64) (calleeStack physAfter slotsAfter deallocSN : Nat)
    (rb0 rbC : MachineRegs) (v : V1State.Chunked.Ct2Sampled)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (hsp_bnd : calleeStack ≤ sp.toNat)
    (hstack : 64 + deallocSN ≤ calleeStack) (hinvC : DropRegsInv rb0 sp x23 rbC) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x190c#64)
      (ctx ∗ regsOwn rbC ∗ StackBelow sp calleeStack ∗
        V1StatePBOwn m.Block (sp + 0x12e0#64) .full ⟨some (.ct2Sampled v)⟩ ∗
        m.Heap physAfter slotsAfter)
      (InnerDropPost11fc pl m.Heap sp x23 calleeStack physAfter slotsAfter rb0) := by
  have hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl := ctx_send_code hctx
  rw [regs_with_sp hinvC.1]; dsimp only [V1StatePBOwn]
  sym_open_inv as ⟨tail, _hbndE0, htail⟩
  have ha12e8 : (sp + 0x12e0#64) + 8#64 = sp + 0x12e8#64 := by rw [BitVec.add_assoc]; rfl
  have ha1358 : (sp + 0x12e0#64) + 0x78#64 = sp + 0x1358#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha12e8, ha1358]
  refine Reaches.mono_pre (by generalize ctx = c; sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _) ?_
  refine reaches_with_subAtom dropSub190cAtom 0x190c 0 hcode dropSub190cAtom_ok rfl fun _ => ?_
  sym_steps to 0x24; sym_branch _hbr; sym_bind_regs rbArm
  refine reaches_exit_dropSub190c 0x1d94#64
    (by generalize CodeAtomLoaded dropSub190cAtom _ = subC; sep_frame; exact Entails.rfl)
    (by rw [shiftAtomPl_atomAddr_self]; simp only [BitVec.add_assoc]; rfl) ?_
  refine reaches_forget_u64 (sp + 0x12e0#64) 0x800000000000000a#64
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x1358#64) 104 (by sep_frame; exact Entails.rfl) htail ?_
  dsimp only [ChunkedCt2SampledPBOwn]; sym_open_inv as ⟨_hbnd70⟩
  have ha1320 : (sp + 0x12e8#64) + 0x38#64 = sp + 0x1320#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1320]
  exact Reaches.mono_pre (by sep_perm)
    (finish_arm_1d94 m sp x23 calleeStack physAfter slotsAfter deallocSN
      rb0 rbArm v.sendingCt2 v.uc hpl hctx hdealloc hsp_al hsp_bnd hstack
      (dropRegsInv_of_step hinvC))

set_option maxHeartbeats 400000 in
/-- Executes `0x190c..0x11fc`: drops `optInner` at `sp + 0x12e0..0x13c0` across `none`, `V1State`
`none`, and all 11 `V1State.InnerState` constructors (`0-sorry`). -/
theorem drop_inner_190c_to_11fc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sp x23 : BitVec 64) (calleeStack physAfter slotsAfter deallocSN : Nat)
    (rb0 rbC : MachineRegs) (optInner : Option PqRatchetState.Inner)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hsp_al : sp.toNat % 16 = 0) (hsp_bnd : calleeStack ≤ sp.toNat)
    (hstack : 64 + deallocSN ≤ calleeStack)
    (hinvC : DropRegsInv rb0 sp x23 rbC) (hx19C : rbC.x19 = sp + 0x1260#64) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x190c#64)
      (ctx ∗ regsOwn rbC ∗ StackBelow sp calleeStack ∗
        OptPqRatchetInnerPBOwn m.Block (sp + 0x12e0#64) .full optInner ∗
        m.Heap physAfter slotsAfter)
      (InnerDropPost11fc pl m.Heap sp x23 calleeStack physAfter slotsAfter rb0) := by
  have hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl := ctx_send_code hctx
  have hjt : ctx ⊢ RODataAtomLoaded spqrSendCoinsJtAtom pl := ctx_send_jt hctx
  have hstack0 : deallocSN ≤ calleeStack := by omega
  cases optInner with
  | none =>
    exact drop_niche_minus3_190c m sp x23 calleeStack physAfter slotsAfter rb0 rbC hcode hsp_al hinvC
  | some inner =>
    cases inner with
    | v1 pb =>
      cases hpb : pb.innerState with
      | none =>
        have hpbeq : pb = ⟨none⟩ := by cases pb; dsimp at hpb; subst hpb; rfl
        subst hpbeq; dsimp only [OptPqRatchetInnerPBOwn]
        exact drop_niche_minus2_190c m sp x23 calleeStack physAfter slotsAfter rb0 rbC hcode hsp_al hinvC
      | some st =>
        have hpbeq : pb = ⟨some st⟩ := by cases pb; dsimp at hpb; subst hpb; rfl
        subst hpbeq; dsimp only [OptPqRatchetInnerPBOwn, V1StatePBOwn]
        cases st with
        | keysUnsampled v =>
          dsimp only [ChunkedKeysUnsampledPBOwn]
          use_step_jt step_jt_0, 0x40, (sp + 0x1320#64), 160
          exact Reaches.mono_pre (by sep_perm)
            (finish_arm_1c38 m sp x23 calleeStack physAfter slotsAfter deallocSN
              rb0 rbArm v.uc hpl hcode hdealloc hsp_al hsp_bnd hstack0 hinvArm)
        | keysSampled v =>
          dsimp only; use_step_jt step_jt_1, 0xa8, (sp + 0x1388#64), 56
          dsimp only [ChunkedKeysSampledPBOwn]; sym_open_inv as ⟨_hbndA0⟩
          have ha1350 : (sp + 0x12e8#64) + 0x68#64 = sp + 0x1350#64 := by rw [BitVec.add_assoc]; rfl
          rw [ha1350, optHeaderSent_eq_uc2]
          exact Reaches.mono_pre (by sep_perm)
            (finish_arm_194c m sp x23 calleeStack physAfter slotsAfter deallocSN
              rb0 rbArm (v.uc.map fun u => (u.ek, u.dk, u.auth, u.epoch)) v.sendingHdr
              hpl hctx hdealloc hsp_al hsp_bnd hstack hinvArm)
        | headerSent v =>
          dsimp only; use_step_jt step_jt_2, 0xb8, (sp + 0x1398#64), 0x28
          dsimp only [ChunkedHeaderSentPBOwn]; sym_open_inv as ⟨_hbndB0⟩
          have ha1338 : (sp + 0x12e8#64) + 0x50#64 = sp + 0x1338#64 := by rw [BitVec.add_assoc]; rfl
          have ha1370 : (sp + 0x12e8#64) + 0x88#64 = sp + 0x1370#64 := by rw [BitVec.add_assoc]; rfl
          rw [ha1338, ha1370]
          exact Reaches.mono_pre (by sep_perm)
            (finish_arm_1b38 m sp x23 calleeStack physAfter slotsAfter deallocSN
              rb0 rbArm v.uc v.sendingEk v.receivingCt1
              hpl hctx hdealloc hsp_al hsp_bnd hstack hinvArm)
        | ct1Received v =>
          dsimp only; use_step_jt step_jt_3, 0xa8, (sp + 0x1388#64), 56
          dsimp only [ChunkedCt1ReceivedPBOwn]; sym_open_inv as ⟨_hbndA0⟩
          have ha1350 : (sp + 0x12e8#64) + 0x68#64 = sp + 0x1350#64 := by rw [BitVec.add_assoc]; rfl
          rw [ha1350, optEkSentCt1Received_eq_uc2]
          exact Reaches.mono_pre (by sep_perm)
            (finish_arm_194c m sp x23 calleeStack physAfter slotsAfter deallocSN
              rb0 rbArm (v.uc.map fun u => (u.dk, u.ct1, u.auth, u.epoch)) v.sendingEk
              hpl hctx hdealloc hsp_al hsp_bnd hstack hinvArm)
        | ekSentCt1Received v =>
          dsimp only; use_step_jt step_jt_4, 0x98, (sp + 0x1378#64), 0x48
          dsimp only [ChunkedEkSentCt1ReceivedPBOwn]; sym_open_inv as ⟨_hbnd90⟩
          have ha1350 : (sp + 0x12e8#64) + 0x68#64 = sp + 0x1350#64 := by rw [BitVec.add_assoc]; rfl
          rw [ha1350]
          exact Reaches.mono_pre (by sep_perm)
            (finish_arm_1a3c m sp x23 calleeStack physAfter slotsAfter deallocSN
              rb0 rbArm v.uc v.receivingCt2
              hpl hcode hdealloc hsp_al hsp_bnd hstack0 hinvArm)
        | noHeaderReceived v =>
          dsimp only; use_step_jt step_jt_5, 0x68, (sp + 0x1348#64), 120
          dsimp only [ChunkedNoHeaderReceivedPBOwn]; sym_open_inv as ⟨_hbnd60⟩
          have ha1310 : (sp + 0x12e8#64) + 0x28#64 = sp + 0x1310#64 := by rw [BitVec.add_assoc]; rfl
          rw [ha1310]
          exact Reaches.mono_pre (by sep_perm)
            (finish_arm_1c6c m sp x23 calleeStack physAfter slotsAfter deallocSN
              rb0 rbArm v.receivingHdr v.uc
              hpl hcode hdealloc hsp_al hsp_bnd hstack0 hinvArm)
        | headerReceived v =>
          dsimp only; use_step_jt step_jt_6, 0x80, (sp + 0x1360#64), 0x60
          dsimp only [ChunkedHeaderReceivedPBOwn]; sym_open_inv as ⟨_hbnd78⟩
          have ha1338 : (sp + 0x12e8#64) + 0x50#64 = sp + 0x1338#64 := by rw [BitVec.add_assoc]; rfl
          rw [ha1338]
          exact Reaches.mono_pre (by sep_perm)
            (finish_arm_1ce8 m sp x23 calleeStack physAfter slotsAfter deallocSN
              rb0 rbArm v.uc v.receivingEk
              hpl hcode hdealloc hsp_al hsp_bnd hstack0 hinvArm)
        | ct1Sampled v =>
          exact drop_ct1Sampled_190c m sp x23 calleeStack physAfter slotsAfter deallocSN
            rb0 rbC v hpl hctx hdealloc hsp_al hsp_bnd hstack hinvC hx19C
        | ekReceivedCt1Sampled v =>
          dsimp only; use_step_jt step_jt_8, 0xc0, (sp + 0x13a0#64), 32
          dsimp only [ChunkedEkReceivedCt1SampledPBOwn]; sym_open_inv as ⟨_hbndB8⟩
          have ha1368 : (sp + 0x12e8#64) + 0x80#64 = sp + 0x1368#64 := by rw [BitVec.add_assoc]; rfl
          rw [ha1368]
          exact Reaches.mono_pre (by sep_perm)
            (finish_arm_1de0 m sp x23 calleeStack physAfter slotsAfter deallocSN
              rb0 rbArm v.uc v.sendingCt1 hpl hctx hdealloc hsp_al hsp_bnd hstack hinvArm)
        | ct1Acknowledged v =>
          dsimp only; use_step_jt step_jt_9, 0xb0, (sp + 0x1390#64), 0x30
          dsimp only [ChunkedCt1AcknowledgedPBOwn]; sym_open_inv as ⟨_hbndA8⟩
          have _hv1af0 := hpl.no_veneers spqrSendCoinsAtom.id 0x1af0
          have ha1368 : (sp + 0x12e8#64) + 0x80#64 = sp + 0x1368#64 := by rw [BitVec.add_assoc]; rfl
          rw [ha1368, regs_with_sp hinvArm.1]; sym_steps to 0x1af0
          sym_call (drop_opt_pb_ct1_sent_fixed_ok m (sp + 0x12e8#64) v.uc physAfter slotsAfter deallocSN hpl hctx hdealloc)
          rw [callee_saved_regs_eq hcs]
          refine reaches_merge_uninit_at (sp + 0x12e0#64) (sp + 0x12e8#64) 8 0x80 0x88
            (by rw [BitVec.add_assoc]; rfl) rfl (by decide) (by sep_frame; exact Entails.rfl) ?_
          exact Reaches.mono_pre (by sep_perm)
            (finish_opt_poly_dec_1af4 m sp x23 calleeStack physAfter slotsAfter deallocSN
              rb0 rb_ret v.receivingEk hpl hcode hdealloc hsp_al hsp_bnd (by omega)
              (dropRegsInv_of_cs hcs rfl hinvArm.2.1 hinvArm.2.2) (merge_dec_mid sp 0x88 0x1368 0x1390 0x30))
        | ct2Sampled v =>
          exact drop_ct2Sampled_190c m sp x23 calleeStack physAfter slotsAfter deallocSN
            rb0 rbC v hpl hctx hdealloc hsp_al hsp_bnd hstack hinvC

/-! ## 3. Top-Level `0x18bc` Cut-Point Closure (`send_drop_state_18bc_ok`) -/

set_option maxHeartbeats 400000 in
/-- Full `0x18bc` state-drop cut-point closure (`0x18bc..0x19c0`, `0x1a3c..0x1e68` -> `0x11fc` ->
`send_drop_exit_11fc_ok`, `0-sorry`). -/
theorem send_drop_state_18bc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (K : MlKem) (m : MallocngIface onExit pl)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack deallocSN : Nat)
    (rb0 rb : MachineRegs) (newPb : PqRatchetState)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hdealloc : DeallocOk pl ctx m deallocSN)
    (hstack : 64 + deallocSN ≤ calleeStack) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x18bc#64)
      (ctx ∗ SendDropStateAt18bc pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rb newPb)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  have hcode : ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl := ctx_send_code hctx
  dsimp only [SendDropStateAt18bc, PqRatchetStatePBOwn]
  sym_open_inv as
    ⟨physAfter, slotsAfter, hsp, hsp0_al, hsp0_bnd, hsimd, hx21_19, hx25, hpa, hsa, _hbnd160⟩
  let sp : BitVec 64 := rb0.sp - 0x1f80#64
  have hsp_al : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hsp_bnd : calleeStack ≤ sp.toNat := by dsimp only [sp]; bv_omega
  have ha12e0 : (sp + 0x1260#64) + 0x80#64 = sp + 0x12e0#64 := by rw [BitVec.add_assoc]; rfl
  change Reaches onExit _
    (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
      ptsToUninit sp 0x60 ∗ ChainSlotAt0x60 m.Block sp rb.x23 ∗
      ptsToUninit (sp + 0xb0#64) (0x1260 - 0xb0) ∗
      OptVersionNegotiationPBOwn m.Block (sp + 0x1260#64) .full newPb.versionNegotiation ∗
      OptChainPBOwn m.Block ((sp + 0x1260#64) + 0x30#64) .full newPb.chain ∗
      OptPqRatchetInnerPBOwn m.Block ((sp + 0x1260#64) + 0x80#64) .full newPb.inner ∗
      ptsToUninit (sp + 0x13c0#64) (0x1f20 - 0x13c0) ∗
      SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
      SendResultOwn m.Block sretPtr .full
        (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 ∗
      RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
      CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
        (spqrSendTapeAfter F K stateBs tape) ∗
      m.Heap physAfter slotsAfter) _
  rw [ha12e0]
  let outerFrame : SepProp :=
    ptsToUninit sp 0x60 ∗ ChainSlotAt0x60 m.Block sp rb.x23 ∗
    ptsToUninit (sp + 0xb0#64) (0x1260 - 0xb0) ∗
    ptsToUninit (sp + 0x13c0#64) (0x1f20 - 0x13c0) ∗
    SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
    SendResultOwn m.Block sretPtr .full
      (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 ∗
    RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
    CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
      (spqrSendTapeAfter F K stateBs tape)
  have hvn := drop_vn_18bc_to_18fc_ok m sp calleeStack physAfter slotsAfter deallocSN
    rb0 rb newPb.versionNegotiation hpl hcode hdealloc hsp_al hsp_bnd (by omega)
    ⟨hsp, rfl, hsimd⟩ hx21_19
  refine reaches_bind_framed
    (Frame := ctx ∗ OptChainPBOwn m.Block ((sp + 0x1260#64) + 0x30#64) .full newPb.chain ∗
      OptPqRatchetInnerPBOwn m.Block (sp + 0x12e0#64) .full newPb.inner ∗ outerFrame)
    (by dsimp only [outerFrame]; (conv_lhs => rw [pers_dup ctx]); sep_perm) hvn ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun rbB => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hinvB, hx19B, hx25B⟩ => ?_
  have hchain := drop_chain_18fc_to_190c_ok m sp rb.x23 calleeStack physAfter slotsAfter deallocSN
    rb0 rbB newPb.chain hpl hctx hdealloc hsp_al hsp_bnd (by omega)
    hinvB hx19B (by rw [hx25B]; exact hx25)
  refine reaches_bind_framed
    (Frame := ctx ∗ OptPqRatchetInnerPBOwn m.Block (sp + 0x12e0#64) .full newPb.inner ∗ outerFrame)
    (by (conv_lhs => rw [pers_dup ctx]); sep_perm) hchain ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun rbC => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hinvC, hx19C⟩ => ?_
  have hinner : ReachesAt onExit
      (pl.atomAddr spqrSendCoinsAtom.id + 0x190c#64)
      (pl.atomAddr spqrSendCoinsAtom.id + 0x11fc#64) _ _ :=
    drop_inner_190c_to_11fc_ok m sp rb.x23 calleeStack physAfter slotsAfter deallocSN
      rb0 rbC newPb.inner hpl hctx hdealloc hsp_al hsp_bnd hstack hinvC hx19C
  refine reaches_bind_framed (Frame := ctx ∗ ptsToUninit (sp + 0x1260#64) 0x80 ∗ outerFrame)
    (by (conv_lhs => rw [pers_dup ctx]); sep_perm) hinner ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun rbD => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun hinvD => ?_
  dsimp only [outerFrame]
  refine reaches_merge_uninit_at (sp + 0xb0#64) (sp + 0x1260#64) (0x1260 - 0xb0) 0x80
    (0x12e0 - 0xb0) (by rw [BitVec.add_assoc]; rfl) rfl (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_at (sp + 0xb0#64) (sp + 0x12e0#64) (0x12e0 - 0xb0) 0xe0
    (0x13c0 - 0xb0) (by rw [BitVec.add_assoc]; rfl) rfl (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_at (sp + 0xb0#64) (sp + 0x13c0#64) (0x13c0 - 0xb0) (0x1f20 - 0x13c0)
    (0x1f20 - 0xb0) (by rw [BitVec.add_assoc]; rfl) rfl (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_
    (send_drop_exit_11fc_ok F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rbD hcode)
  dsimp only [SendDropExitAt11fc, ChainSlotAt0x60]; rw [hinvD.2.1]
  by_cases hx23 : rb.x23 = vecNoneNicheWord
  · simp only [hx23, ite_true]; dsimp only [SendDropChainAt1204, sp]
    refine Entails.trans (by generalize ctx = c; sep_frame; exact Entails.rfl) (sepConj_mono_right ctx ?_)
    refine Entails.trans ?_ (sepExists_intro _ physAfter)
    refine Entails.trans ?_ (sepExists_intro _ slotsAfter)
    exact pure_sepConj_intro_left ⟨hinvD.1, hsp0_al, hsp0_bnd, hinvD.2.2, hpa, hsa⟩ (by sep_perm)
  · simp only [hx23, ite_false]
    have hm1 : (ptsToUninit sp 0x60 ∗ ptsToUninit (sp + 0x60#64) 0x50) ⊢ ptsToUninit sp 0xb0 := by
      rw [show (0xb0 : Nat) = 0x60 + 0x50 from rfl, Carbon.ptsToUninit_add (by decide)]; exact Entails.rfl
    have hm2 : (ptsToUninit sp 0xb0 ∗ ptsToUninit (sp + 0xb0#64) (0x1f20 - 0xb0)) ⊢ ptsToUninit sp 0x1f20 := by
      rw [show (0x1f20 : Nat) = 0xb0 + (0x1f20 - 0xb0) from rfl, Carbon.ptsToUninit_add (by decide)]; exact Entails.rfl
    dsimp only [SendEpilogueAt121c, sp] at hm1 hm2 ⊢
    refine Entails.trans (by generalize ctx = c; sep_frame; exact Entails.rfl) (sepConj_mono_right ctx ?_)
    refine Entails.trans ?_ (sepExists_intro _ physAfter)
    refine Entails.trans ?_ (sepExists_intro _ slotsAfter)
    refine pure_sepConj_intro_left ⟨hinvD.1, hsp0_al, hsp0_bnd, hinvD.2.2, hpa, hsa⟩ ?_
    refine Entails.trans (by sep_frame; exact Entails.rfl :
      _ ⊢ ((ptsToUninit (rb0.sp - 0x1f80#64) 0x60 ∗
            ptsToUninit (rb0.sp - 0x1f80#64 + 0x60#64) 0x50) ∗
            ptsToUninit (rb0.sp - 0x1f80#64 + 0xb0#64) (0x1f20 - 0xb0)) ∗ _) ?_
    refine Entails.trans (Carbon.sepConj_mono_left _
      (Entails.trans (Carbon.sepConj_mono_left _ hm1) hm2)) ?_
    sep_perm

/-- `CliSpqrSendExtDeps` wrapper for `send_drop_state_18bc_ok`. -/
theorem send_drop_state_18bc_deps_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    (m : MallocngIface onExit pl) (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed calleeStack : Nat)
    (rb0 rb : MachineRegs) (newPb : PqRatchetState)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    (hstack : 64 + m.freeStackNeed ≤ calleeStack) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x18bc#64)
      (ctx ∗ SendDropStateAt18bc pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rb newPb)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) :=
  send_drop_state_18bc_ok F K m sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape
    physAvail slotsAvail physNeed slotsNeed calleeStack m.freeStackNeed rb0 rb newPb
    hpl hctx (deallocOk_of_deps m deps hrt_ctx hm_ctx) hstack

end LibsignalBinary.Proofs.Cli.SpqrSendStateDrop
