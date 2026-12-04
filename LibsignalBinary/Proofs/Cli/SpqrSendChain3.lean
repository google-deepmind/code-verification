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
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChain1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import LibsignalBinary.Proofs.Cli.SpqrSendChainLayout
import LibsignalBinary.Proofs.Cli.SpqrSendChainCleanup
import LibsignalBinary.Proofs.Cli.SpqrSendChainTail
import LibsignalBinary.Proofs.Cli.SpqrSendChain2
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom

/-!
# `spqr::send::<Coins>` Chain Stage 1 Closure & `Chain::into_pb` Bridge (`Cli.SpqrSendChain3`)

Proves `0-sorry` Stage 1b Arm B (`0x0df4..0x0d60`), full Stage 1 (`0x0c00..0x0d60`),
`chain_send_key_resolved_ok`, and `Chain::into_pb` (`0x0ed8..0x0fa4`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendChain3

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs emp ptsTo ptsToU32
  ptsToUninit regsOwn StackBelow Reaches sepConj_assoc sepExists_intro
  sepExists_sepConj_left pure_sepConj_intro_left pure_sepConj_elim_left)
open Carbon.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem Version Error Chain
  VersionNegotiationPB PqRatchetState V1State V1Send Send spqrPolyApi spqrAuthApi spqrDeps
  spqrHkdfWith pqRatchetStateToPb chainFromVersionNegotiation sendAfterStates send)
open CryptoVerification.SpqrV1Sync.SendTotal (BOkTight)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn OptChainParamsPBOwn ChainOwn
  OptChainPBOwn VersionNegotiationPBOwn OptVersionNegotiationPBOwn MessageOwn ChainResultOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (StatesOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad spqrSendTapeAfter
  optAllocPhysCost optAllocSlotsCost chainSendKeyCallSpec
  chainIntoPbSpec_frameX16 chainIntoPbSpec_frameX30
  chainFromVnCallSpec_frameX16 chainFromVnCallSpec_frameX30)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets CliSpqrSendExtDeps spqrSendNextPtrAfter)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (DeallocOk reaches_forget_ptsTo reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (SimdCalleeSaved SavedCalleeRegsOwn
  ChainSlotAt0x60 SplitOptChainPBOwn SplitMsgKeyVecOwn SendExitPost SendDropExitAt11fc
  SendEncodeAt1004 SendChainAt0c00)
open LibsignalBinary.Proofs.Cli.SpqrSendChainPure (sendAfterStates_missing_chain_vn
  sendAfterStates_chainFromVn_err sendChainPhysNeed sendChainSlotsNeed
  sendChainCalleeStack sendChainCalleeStack_bounds slt_zero_i32_iff)
open LibsignalBinary.Proofs.Cli.SpqrSendChainLayout (ctx_spqr_send_code dealloc_ctx_ok
  spqrErrorOwn_to_raw24 OptEsMovedRest chainPBOwn_unpack_split reaches_forget_messageOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendChainCleanup (reaches_to_ctx_regs
  reaches_entails_at simdCalleeSaved_step cleanup_0f14_ok cleanup_0f3c_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendChainTail (send_serialize_0fa4_ok send_vn_le_zero_0f80_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendChain1 (SendChainAt0d60 step_reloc_0c00_to_0c80_ok
  chainSub0c80Atom chainSub0c80Atom_ok regsOwn_set_sp_x25_x26 reaches_to_subCtx reaches_sub_pull
  reaches_sub_entails reaches_exit_sub add_one_eq_zero_iff_niche split_24_into_16_8
  leBytes128_readSlice_exact leBytes64_readSlice_exact split_72_slices)
open LibsignalBinary.Proofs.Cli.SpqrSendChain2 (chainSub1240Atom chainSub1240Atom_ok
  reaches_peek_optVn_word0 step_chain_from_pb_0c84_ok step_vn_ok_0e1c_to_0d60_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl
  shiftAtomPl_atomAddr_self shiftAtomPl_no_veneers liftSymOk reaches_with_subAtom)

attribute [local irreducible]
  CliSpqrSendLoadedCtx coinsTapePad spqrSendTapeAfter spqrSendNextPtrAfter
  send sendAfterStates pqRatchetStateToPb
set_option maxRecDepth 100000

attribute [local simp]
  chainIntoPbSpec_frameX16 chainIntoPbSpec_frameX30
  chainFromVnCallSpec_frameX16 chainFromVnCallSpec_frameX30

theorem regsOwn_set_sp (r : MachineRegs) (sp : BitVec 64) (hsp : r.sp = sp) :
    regsOwn r = regsOwn { r with sp := sp } := by
  congr 1; cases r; dsimp only at hsp ⊢; subst hsp; rfl

theorem regsOwn_set_sp_pstate (r : MachineRegs) (sp : BitVec 64) (pst : PState)
    (hsp : r.sp = sp) (hp : r.pstate = pst) :
    regsOwn r = regsOwn { r with sp := sp, pstate := pst } := by
  congr 1; cases r; dsimp only at hsp hp ⊢; subst hsp hp; rfl

private theorem regsOwn_set_sp_x28 (r : MachineRegs) (sp v28 : BitVec 64)
    (hsp : r.sp = sp) (h28 : r.x28 = v28) :
    regsOwn r = regsOwn { r with sp := sp, x28 := v28 } := by
  congr 1; cases r; dsimp only at hsp h28 ⊢; subst hsp h28; rfl

/-! ## 1. Stage 1b Arm B (`0x0df4..0x0d60`) & Full Stage 1 (`0x0c00..0x0d60`) -/

set_option maxHeartbeats 400000 in
private theorem step_chain_none_0df4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {B : CliSpqrSendBudgets} (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hdealloc : DeallocOk pl ctx m m.freeStackNeed)
    {sretPtr stateHdrPtr nextPtr : BitVec 64} {dqState dqTape : Dfrac} {stateBs tape esBs16 : List (BitVec 8)}
    {physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed calleeStack physMid slotsMid : Nat}
    {rb0 rb1 : MachineRegs} {stPb : PqRatchetState} {sOut : V1Send spqrPolyApi (spqrAuthApi F)}
    (hbok_out : BOkTight sOut.state)
    (hsp_eq : rb1.sp = rb0.sp - 0x1f80#64) (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hsimd : SimdCalleeSaved rb0 rb1)
    (hx19 : rb1.x19 = sretPtr) (hx22 : rb1.x22 = sOut.msg.epoch)
    (hx25 : rb1.x25 = (rb0.sp - 0x1f80#64) + 0x550#64) (hx26 : rb1.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx28 : rb1.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rb1.x29 = rb0.sp - 0x60#64)
    (hx23_eq : rb1.x23 = vecNoneNicheWord) (hch_none : stPb.chain = none) (hes16 : esBs16.length = 16)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (hcal_sn : sendChainCalleeStack m B ≤ calleeStack)
    (heq_send : (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 =
      sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state)
    (hnp : ∀ p, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state ≠ .error (.panic p))
    (hout_len : ∀ out, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state = .ok out → out.state.length < 2 ^ 31)
    (hcp_le : sendChainPhysNeed F B encodePhysNeed stPb sOut ≤ physMid)
    (hcs_le : sendChainSlotsNeed F B encodeSlotsNeed stPb sOut ≤ slotsMid)
    (hpa_rem : physAvail - physNeed ≤ physMid - sendChainPhysNeed F B encodePhysNeed stPb sOut)
    (hsa_rem : slotsAvail - slotsNeed ≤ slotsMid - sendChainSlotsNeed F B encodeSlotsNeed stPb sOut)
    (hdrop_exit : ∀ rbExit : MachineRegs, Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x11fc#64)
      (ctx ∗ SendDropExitAt11fc pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rbExit)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0))
    (hencode : ∀ (rbE : MachineRegs) (newPb : PqRatchetState) (v1Pb' : V1State) (out : Send) (mk : List (BitVec 8)),
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1004#64)
        (ctx ∗ SendEncodeAt1004 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed
          calleeStack rb0 rbE newPb v1Pb' out mk)
        (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0))
    (hk : ∀ (rbOut : MachineRegs) (ch0 : Chain), Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0d60#64)
      (ctx ∗ SendChainAt0d60 pl F K B m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape esBs16 physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed
        calleeStack rb0 rbOut stPb sOut ch0)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0df4#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x30 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain ∗ ptsToUninit (sp + 0xb0#64) 0xe0 ∗
        StatesOwn m.Block (sp + 0x190#64) .full sOut.state ∗ ptsToUninit (sp + 0x530#64) (0x1bc0 - 0x530) ∗
        ptsTo (sp + 0x1bc0#64) .full esBs16 ∗ OptEsMovedRest m.Block rb1.x21 rb1.x27 esBs16 sOut.key ∗
        ptsToUninit (sp + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ MessageOwn (sp + 0x1d70#64) .full sOut.msg ∗
        ptsToUninit (sp + 0x1da0#64) (0x1f20 - 0x1da0) ∗ SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
        ptsToUninit sretPtr 0x48 ∗ RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
          (spqrSendTapeAfter F K stateBs tape) ∗ m.Heap physMid slotsMid)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  dsimp only; set sp := rb0.sp - 0x1f80#64
  have hcode := ctx_spqr_send_code hctx
  have hven198 := shiftAtomPl_no_veneers (parentId := spqrSendCoinsAtom.id)
    (subId := chainSub0c80Atom.id) (startOff := 0x0c80) hpl.no_veneers chainSub0c80Atom.id 0x198
  let plSub := shiftAtomPl pl spqrSendCoinsAtom.id chainSub0c80Atom.id 0x0c80
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsn := sendChainCalleeStack_bounds hcal_sn
  have hslot60 : OptChainPBOwn m.Block (sp + 0x60#64) .full stPb.chain = ChainSlotAt0x60 m.Block sp rb1.x23 := by
    rw [hch_none, hx23_eq]; simp [ChainSlotAt0x60]
  rw [hslot60, regsOwn_set_sp rb1 sp hsp_eq]
  refine reaches_peek_optVn_word0 m.Block (sp + 0x30#64) stPb.versionNegotiation
    (by sep_frame; exact Entails.rfl) fun wVn restVn hwVn_iff hrepackVn => ?_
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  refine reaches_with_subAtom chainSub0c80Atom 0x0c80 0x174 hcode chainSub0c80Atom_ok rfl fun _ => ?_
  sym_steps to 0x17c; sym_branch hbvn
  · refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0f3c#64
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
      (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
    have hvn_none : stPb.versionNegotiation = none :=
      hwVn_iff.mp ((add_one_eq_zero_iff_niche wVn).mp (by simpa using hbvn))
    sym_bind_regs rNone
    refine reaches_entails_at _ _ (by sep_frame; exact Entails.rfl) hrepackVn ?_
    refine reaches_forget_ptsTo (sp + 0x1bc0#64) 16 (by sep_frame; exact Entails.rfl) hes16 ?_
    refine reaches_forget_messageOwn (sp + 0x1d70#64) sOut.msg (by sep_frame; exact Entails.rfl) ?_
    have hm530 : ptsToUninit (sp + 0x530#64) (0x1f20 - 0x530) =
        (ptsToUninit (sp + 0x530#64) (0x1bc0 - 0x530) ∗ ptsToUninit (sp + 0x1bc0#64) 16 ∗
         ptsToUninit (sp + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ ptsToUninit (sp + 0x1d70#64) 0x30 ∗
         ptsToUninit (sp + 0x1da0#64) (0x1f20 - 0x1da0)) := by
      rw [show (0x1f20 - 0x530 : Nat) = (0x1bc0 - 0x530) + (16 + ((0x1d70 - 0x1bd0) + (0x30 + (0x1f20 - 0x1da0)))) from rfl]
      (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
    have hcost0 : sendChainPhysNeed F B encodePhysNeed stPb sOut = 0 ∧
        sendChainSlotsNeed F B encodeSlotsNeed stPb sOut = 0 := by simp [sendChainPhysNeed, sendChainSlotsNeed, hch_none, hvn_none]
    have hres_err := heq_send.trans (sendAfterStates_missing_chain_vn hch_none hvn_none)
    refine Reaches.mono_pre ?_
      (cleanup_0f3c_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape esBs16 physAvail slotsAvail physNeed slotsNeed calleeStack physMid slotsMid
        rb0 rNone stPb sOut.state sOut.key rfl hsp0_al hsp0_bnd
        (by dsimp [rNone]; exact hsimd) (by dsimp [rNone]; exact hx19) hsret_bnd
        hres_err (by omega) (by omega) hsn.2.2.1 hdrop_exit)
    dsimp only [rNone, sp] at hm530 ⊢; rw [hm530]; sep_perm
  · refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) hrepackVn ?_
    cases hvn : stPb.versionNegotiation with
    | none => exfalso; exact Bool.eq_false_iff.mp hbvn ((add_one_eq_zero_iff_niche wVn).mpr (hwVn_iff.mpr hvn))
    | some vn =>
      dsimp only [OptVersionNegotiationPBOwn]; unfold VersionNegotiationPBOwn
      refine reaches_sub_pull (CodeAtomLoaded chainSub0c80Atom plSub) ctx (∃ₛ vnPad, _)
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun vnPad => ?_
      rw [sepConj_assoc]; refine Reaches.pure_left fun hvn_bd => ?_
      rw [show (sp + 0x30#64) + 0x28#64 = sp + 0x58#64 by bv_omega]
      refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x188
      have hrepack_some :
          (SpqrByteVecOwn m.Block (sp + 0x30#64) .full vn.authKey ∗
           OptChainParamsPBOwn ((sp + 0x30#64) + 0x18#64) .full vn.chainParams ∗
           ptsToU32 ((sp + 0x30#64) + 0x24#64) .full vn.direction ∗
           ptsToU32 (sp + 0x58#64) .full vn.minVersion ∗ ptsTo ((sp + 0x30#64) + 0x2c#64) .full vnPad) ⊢
          VersionNegotiationPBOwn m.Block (sp + 0x30#64) .full vn := by
        unfold VersionNegotiationPBOwn; rw [show (sp + 0x30#64) + 0x28#64 = sp + 0x58#64 by bv_omega]
        refine Entails.trans ?_ (sepExists_intro _ vnPad); exact pure_sepConj_intro_left hvn_bd Entails.rfl
      sym_branch hble
      · refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0f80#64
          (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
          (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
        refine reaches_entails_at _ _ (by sep_frame; exact Entails.rfl) hrepack_some ?_
        refine reaches_forget_ptsTo (sp + 0x1bc0#64) 16 (by sep_frame; exact Entails.rfl) hes16 ?_
        have hm530_le : ptsToUninit (sp + 0x530#64) (0x1d70 - 0x530) =
            (ptsToUninit (sp + 0x530#64) (0x1bc0 - 0x530) ∗ ptsToUninit (sp + 0x1bc0#64) 16 ∗
             ptsToUninit (sp + 0x1bd0#64) (0x1d70 - 0x1bd0)) := by
          rw [show (0x1d70 - 0x530 : Nat) = (0x1bc0 - 0x530) + (16 + (0x1d70 - 0x1bd0)) from rfl]
          (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
        refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
        sym_bind_regs rLe
        have hslt_false : Version.v0.toI32.slt vn.minVersion = false := by
          rw [slt_zero_i32_iff]; have hsle : vn.minVersion.sle 0#32 = true := by simpa using hble
          simp [hsle]
        have hcost_le : sendChainPhysNeed F B encodePhysNeed stPb sOut =
              B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed ∧
            sendChainSlotsNeed F B encodeSlotsNeed stPb sOut =
              B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed := by
          simp [sendChainPhysNeed, sendChainSlotsNeed, hch_none, hvn, hslt_false]
        refine Reaches.mono_pre ?_
          (send_vn_le_zero_0f80_ok deps hpl hctx hrt_ctx sretPtr stateHdrPtr nextPtr dqState dqTape
            stateBs tape esBs16 physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed
            calleeStack physMid slotsMid rb0 rLe stPb vn sOut hbok_out rfl hsp0_al hsp0_bnd
            (by dsimp [rLe]; exact hsimd) (by dsimp [rLe]; exact hx19) (by dsimp [rLe]; exact hx26)
            (by dsimp [rLe]; exact hx28) (by dsimp [rLe]; exact hx29) hsret_al hsret_bnd
            hsn.2.2.2.2.2.2.2.2.1 hsn.2.2.2.2.2.2.2.2.2 hch_none hvn hslt_false heq_send hnp hout_len
            (by omega) (by omega) (by omega) (by omega) hencode)
        dsimp only [rLe, sp] at hm530_le ⊢; rw [hvn, hm530_le]; dsimp only [OptVersionNegotiationPBOwn]; sep_perm
      · refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
          (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) hrepack_some ?_
        have hslt_true : Version.v0.toI32.slt vn.minVersion = true := by
          rw [slt_zero_i32_iff]; have hsle : vn.minVersion.sle 0#32 = false := by simpa using hble
          simp [hsle]
        have hvnc_sn : B.chainFromVnStack ≤ calleeStack := hsn.2.2.2.2.2.1
        have h30_al : (sp + 0x30#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
        have h30_bnd : (sp + 0x30#64).toNat + 0x28 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
        have h1260_al : (sp + 0x1260#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
        have h1260_bnd : (sp + 0x1260#64).toNat + 0x58 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
        have hvn_phys : B.chainFromVnPhys ≤ physMid := by
          simp only [sendChainPhysNeed, hch_none, hvn, hslt_true, ↓reduceIte] at hcp_le; omega
        have hvn_slots : B.chainFromVnSlots ≤ slotsMid := by
          simp only [sendChainSlotsNeed, hch_none, hvn, hslt_true, ↓reduceIte] at hcs_le; omega
        have hsplit530 : ptsToUninit (sp + 0x530#64) (0x1bc0 - 0x530) =
            (ptsToUninit (sp + 0x530#64) 0x60 ∗ ptsToUninit (sp + 0x590#64) 16 ∗
             ptsToUninit (sp + 0x5a0#64) 8 ∗ ptsToUninit (sp + 0x5a8#64) (0x1260 - 0x5a8) ∗
             ptsToUninit (sp + 0x1260#64) 0x58 ∗ ptsToUninit (sp + 0x12b8#64) (0x1bc0 - 0x12b8)) := by
          rw [show (0x1bc0 - 0x530 : Nat) = 0x60 + (16 + (8 + ((0x1260 - 0x5a8) + (0x58 + (0x1bc0 - 0x12b8))))) from rfl]
          (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
        rw [hsplit530]
        refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
          (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
        sym_steps to 0x198
        sym_call (liftSymOk chainSub0c80Atom 0x0c80 (deps.chain_from_vn_ok (sp + 0x30#64) (sp + 0x1260#64) .full vn physMid slotsMid))
        have hcs_vn : Carbon.CalleeSavedPreserved _ _ := ‹_›
        have hsimd2 := simdCalleeSaved_step hsimd hcs_vn
        simp only [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right]
        refine Reaches.exists_left fun pa1 => ?_; refine Reaches.exists_left fun sa1 => ?_
        refine reaches_sub_pull (CodeAtomLoaded chainSub0c80Atom plSub) ctx
          ⌜physMid - B.chainFromVnPhys ≤ pa1 ∧ slotsMid - B.chainFromVnSlots ≤ sa1⌝
          (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
        refine Reaches.pure_left fun ⟨hpa1, hsa1⟩ => ?_
        sym_bind_regs rVn
        have hvn_back : VersionNegotiationPBOwn m.Block (sp + 0x30#64) .full vn =
            OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation := by rw [hvn]; rfl
        rw [hvn_back]
        cases hcv : chainFromVersionNegotiation (spqrHkdfWith F) vn with
        | error err =>
          rw [regsOwn_set_sp_x25_x26 rVn sp (sp + 0x550#64) (sp + 0x1260#64) (by dsimp [rVn])
            (by dsimp [rVn]; exact hx25) (by dsimp [rVn]; exact hx26)]
          refine reaches_sub_pull (CodeAtomLoaded chainSub0c80Atom plSub) ctx
            (ChainResultOwn m.Block (sp + 0x1260#64) .full (.error err))
            (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
          dsimp only [ChainResultOwn]
          rw [sepExists_sepConj_left]; refine Reaches.exists_left fun tail56 => ?_
          rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, htail56⟩ => ?_
          refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
            (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
            (spqrErrorOwn_to_raw24 ((sp + 0x1260#64) + 8#64) err) ?_
          refine reaches_sub_pull (CodeAtomLoaded chainSub0c80Atom plSub) ctx (∃ₛ errBs, _)
            (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
          rw [sepExists_sepConj_left]; refine Reaches.exists_left fun errBs => ?_
          rw [sepConj_assoc]; refine Reaches.pure_left fun herr24 => ?_
          rw [show (sp + 0x1260#64) + 8#64 = sp + 0x1268#64 by bv_omega,
              show (sp + 0x1260#64) + 0x20#64 = sp + 0x1280#64 by bv_omega,
              split_24_into_16_8 (sp + 0x1268#64) herr24,
              show (sp + 0x1268#64) + 0x10#64 = sp + 0x1278#64 by bv_omega]
          refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
            (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
          sym_steps to 0x1b4; sym_branch _hbr
          refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x1240#64
            (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
            (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
          refine reaches_with_subAtom chainSub1240Atom 0x1240 0 hcode chainSub1240Atom_ok rfl fun _ => ?_
          sym_step; sym_step; sym_step
          refine reaches_exit_sub chainSub1240Atom 0x1240 ctx 0x0f14#64
            (by generalize CodeAtomLoaded chainSub1240Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
            (by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
          sym_bind_regs rErr
          refine reaches_forget_ptsTo (sp + 0x590#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
          refine reaches_forget_ptsTo (sp + 0x5a0#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
          refine reaches_forget_u64 (sp + 0x1260#64) vecNoneNicheWord (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_ptsTo (sp + 0x1268#64) 16 (by sep_frame; exact Entails.rfl) (by simp [herr24]) ?_
          refine reaches_forget_ptsTo (sp + 0x1278#64) 8 (by sep_frame; exact Entails.rfl) (by simp [herr24]) ?_
          refine reaches_forget_ptsTo (sp + 0x1280#64) 56 (by sep_frame; exact Entails.rfl) htail56 ?_
          refine reaches_forget_ptsTo (sp + 0x1bc0#64) 16 (by sep_frame; exact Entails.rfl) hes16 ?_
          refine reaches_forget_messageOwn (sp + 0x1d70#64) sOut.msg (by sep_frame; exact Entails.rfl) ?_
          have hm530 : ptsToUninit (sp + 0x530#64) (0x1f20 - 0x530) =
              (ptsToUninit (sp + 0x530#64) 0x60 ∗ ptsToUninit (sp + 0x590#64) 16 ∗
               ptsToUninit (sp + 0x5a0#64) 8 ∗ ptsToUninit (sp + 0x5a8#64) (0x1260 - 0x5a8) ∗
               ptsToUninit (sp + 0x1260#64) 8 ∗ ptsToUninit (sp + 0x1268#64) 16 ∗
               ptsToUninit (sp + 0x1278#64) 8 ∗ ptsToUninit (sp + 0x1280#64) 56 ∗
               ptsToUninit (sp + 0x12b8#64) (0x1bc0 - 0x12b8) ∗ ptsToUninit (sp + 0x1bc0#64) 16 ∗
               ptsToUninit (sp + 0x1bd0#64) (0x1d70 - 0x1bd0) ∗ ptsToUninit (sp + 0x1d70#64) 0x30 ∗
               ptsToUninit (sp + 0x1da0#64) (0x1f20 - 0x1da0)) := by
            rw [show (0x1f20 - 0x530 : Nat) = 0x60 + (16 + (8 + ((0x1260 - 0x5a8) + (8 + (16 +
                  (8 + (56 + ((0x1bc0 - 0x12b8) + (16 + ((0x1d70 - 0x1bd0) + (0x30 + (0x1f20 - 0x1da0)))))))))))) from rfl]
            (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
          have hq0_err : leBytes128 rErr.simd.v0 = errBs.take 16 := by dsimp [rErr]; exact leBytes128_readSlice_exact (by simp [herr24])
          have hx8_err : leBytes64 rErr.x8 = errBs.drop 16 := by dsimp [rErr]; exact leBytes64_readSlice_exact (by simp [herr24])
          have hres_err := heq_send.trans (sendAfterStates_chainFromVn_err hch_none hvn hslt_true hcv)
          have hcost_vn : sendChainPhysNeed F B encodePhysNeed stPb sOut = B.chainFromVnPhys ∧
              sendChainSlotsNeed F B encodeSlotsNeed stPb sOut = B.chainFromVnSlots := by
            simp [sendChainPhysNeed, sendChainSlotsNeed, hch_none, hvn, hslt_true, hcv]
          refine Reaches.mono_pre ?_
            (cleanup_0f14_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr dqState dqTape
              stateBs tape esBs16 errBs physAvail slotsAvail physNeed slotsNeed calleeStack pa1 sa1
              rb0 rErr stPb sOut.state sOut.key err rfl hsp0_al hsp0_bnd
              (by dsimp [rErr]; exact hsimd2) (by dsimp [rErr, rVn]; exact hx19) hsret_bnd
              herr24 hq0_err hx8_err hres_err (by omega) (by omega) hsn.2.2.1 hdrop_exit)
          dsimp only [rErr, rVn, sp] at hm530 ⊢; rw [hm530]; sep_perm
        | ok ch0 =>
          dsimp only [ChainResultOwn]
          refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0e1c#64
            (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
            (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
          refine Reaches.mono_pre ?_
            (step_vn_ok_0e1c_to_0d60_ok (rVn := rVn) (physMid := physMid) (slotsMid := slotsMid) (pa1 := pa1) (sa1 := sa1)
              hctx (by dsimp [rVn]) hsp0_al hsp0_bnd hsimd2
              (by dsimp [rVn]; exact hx19) (by dsimp [rVn]; exact hx22)
              (by dsimp [rVn]; exact hx25) (by dsimp [rVn]; exact hx26)
              (by dsimp [rVn]; exact hx28) (by dsimp [rVn]; exact hx29)
              hch_none hvn hslt_true hcv hes16 hsret_al hsret_bnd heq_send hnp
              hcp_le hcs_le hpa_rem hsa_rem hpa1 hsa1 hk)
          have hx23_vn : rVn.x23 = rb1.x23 := rfl
          have hx21_vn : rVn.x21 = rb1.x21 := rfl
          have hx27_vn : rVn.x27 = rb1.x27 := rfl
          dsimp only [sp]; rw [hx23_vn, hx21_vn, hx27_vn]; sep_perm

set_option maxHeartbeats 400000 in
/-- Full Stage 1 (`0x0c00..0x0d60`): executes `step_reloc_0c00_to_0c80_ok`, branches at `0x0c80` on
`stPb.chain`, closes early exits into `SendExitPost`, and delivers `SendChainAt0d60` to `hk`. -/
theorem step_0c00_to_0d60_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {B : CliSpqrSendBudgets} (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm_ctx : ctx ⊢ m.Ctx)
    {sretPtr stateHdrPtr nextPtr : BitVec 64} {dqState dqTape : Dfrac} {stateBs tape : List (BitVec 8)}
    {physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed calleeStack : Nat}
    {rb0 rb : MachineRegs} {stPb : PqRatchetState} {sOut : V1Send spqrPolyApi (spqrAuthApi F)}
    (hbok_out : BOkTight sOut.state)
    (hcal_sn : sendChainCalleeStack m B ≤ calleeStack)
    (hch_max : ∀ cPb ch0, stPb.chain = some cPb → Chain.fromPb cPb = .ok ch0 →
      112 * (ch0.links.length + 1) ≤ MAX_MALLOC_REQ)
    (hout_len : ∀ out, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state = .ok out → out.state.length < 2 ^ 31)
    (hdrop_exit : ∀ rbExit : MachineRegs, Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x11fc#64)
      (ctx ∗ SendDropExitAt11fc pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0 rbExit)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0))
    (hencode : ∀ (rbE : MachineRegs) (newPb : PqRatchetState) (v1Pb' : V1State) (out : Send) (mk : List (BitVec 8)),
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1004#64)
        (ctx ∗ SendEncodeAt1004 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed
          calleeStack rb0 rbE newPb v1Pb' out mk)
        (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0))
    (hk : ∀ (rbOut : MachineRegs) (esBs16 : List (BitVec 8)) (ch0 : Chain),
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0d60#64)
        (ctx ∗ SendChainAt0d60 pl F K B m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape esBs16 physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed
          calleeStack rb0 rbOut stPb sOut ch0)
        (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
      (ctx ∗ SendChainAt0c00 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed
        (sendChainPhysNeed F B encodePhysNeed stPb sOut)
        (sendChainSlotsNeed F B encodeSlotsNeed stPb sOut) calleeStack rb0 rb stPb sOut)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  have hcode := ctx_spqr_send_code hctx
  have hdealloc := dealloc_ctx_ok deps hrt_ctx hm_ctx
  refine step_reloc_0c00_to_0c80_ok hpl hctx hrt_ctx
    fun rb1 esBs16 physMid slotsMid hsp_eq hsp0_al hsp0_bnd hsimd hx19 _hx21 hx22 hx25 hx26 _hx27
        hx28 hx29 hpst hx23_iff hes16 hsret_al hsret_bnd heq_send hnp hcp_le hcs_le hpa_rem hsa_rem => ?_
  have hsp_al : (rb0.sp - 0x1f80#64).toNat % 16 = 0 := by bv_omega
  rw [regsOwn_set_sp_pstate rb1 (rb0.sp - 0x1f80#64) (Carbon.addPState rb1.x23 1#64) hsp_eq hpst]
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  refine reaches_with_subAtom chainSub0c80Atom 0x0c80 0 hcode chainSub0c80Atom_ok rfl fun _ => ?_
  sym_branch hbeq
  · refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0df4#64
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
      (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
    have hx23_eq : rb1.x23 = vecNoneNicheWord := (add_one_eq_zero_iff_niche rb1.x23).mp (by simpa using hbeq)
    have hch_none : stPb.chain = none := hx23_iff.mp hx23_eq
    sym_bind_regs rBr
    refine Reaches.mono_pre ?_
      (step_chain_none_0df4_ok (rb1 := rBr) (physMid := physMid) (slotsMid := slotsMid)
        deps hpl hctx hrt_ctx hdealloc hbok_out rfl hsp0_al hsp0_bnd (by dsimp [rBr]; exact hsimd)
        (by dsimp [rBr]; exact hx19) (by dsimp [rBr]; exact hx22) (by dsimp [rBr]; exact hx25)
        (by dsimp [rBr]; exact hx26) (by dsimp [rBr]; exact hx28) (by dsimp [rBr]; exact hx29)
        (by dsimp [rBr]; exact hx23_eq) hch_none hes16 hsret_al hsret_bnd hcal_sn
        heq_send hnp hout_len hcp_le hcs_le hpa_rem hsa_rem hdrop_exit hencode
        (fun rbOut ch0 => hk rbOut esBs16 ch0))
    have hx21_br : rBr.x21 = rb1.x21 := rfl; have hx27_br : rBr.x27 = rb1.x27 := rfl
    rw [hx21_br, hx27_br]; sep_perm
  · refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0c84#64
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
      (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
    have hx23_ne : rb1.x23 ≠ vecNoneNicheWord := fun h =>
      Bool.eq_false_iff.mp hbeq ((add_one_eq_zero_iff_niche rb1.x23).mpr h)
    cases hch : stPb.chain with
    | none => exact False.elim (hx23_ne (hx23_iff.mpr hch))
    | some cPb =>
      sym_bind_regs rBr
      refine Reaches.mono_pre ?_
        (step_chain_from_pb_0c84_ok (rb1 := rBr) (physMid := physMid) (slotsMid := slotsMid)
          deps hpl hctx hdealloc rfl hsp0_al hsp0_bnd (by dsimp [rBr]; exact hsimd)
          (by dsimp [rBr]; exact hx19) (by dsimp [rBr]; exact hx22) (by dsimp [rBr]; exact hx25)
          (by dsimp [rBr]; exact hx26) (by dsimp [rBr]; exact hx28) (by dsimp [rBr]; exact hx29)
          (by dsimp [rBr]; exact hx23_ne) hch hes16 hsret_al hsret_bnd hcal_sn
          (fun ch0 hfp => hch_max cPb ch0 hch hfp) heq_send hnp hcp_le hcs_le hpa_rem hsa_rem hdrop_exit
          (fun rbOut ch0 => hk rbOut esBs16 ch0))
      have hx21_br : rBr.x21 = rb1.x21 := rfl; have hx27_br : rBr.x27 = rb1.x27 := rfl
      rw [hx21_br, hx27_br, hch]; sep_perm

/-! ## 2. Stage 2 Helpers (`sendAfterChain1Cost`, `chain_send_key_resolved_ok`) & `Chain::into_pb` (`0x0ed8..0x0fa4`) -/

@[expose] def sendAfterChain1Cost (F : ShaCompress) (sendKeyCost : Nat) (intoPbCost : Nat → Nat)
    (tailCost : Nat) (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (ch1 : Chain) : Nat :=
  sendKeyCost + match Chain.sendKey (spqrHkdfWith F) ch1 (sOut.msg.epoch - 1#64) with
  | .error _ => 0 | .ok (ch2, _) => intoPbCost (112 * ch2.links.length) + tailCost

@[expose] def chainSendKeyResolvedSpec (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr sretPtr : BitVec 64) (ch ch' : Chain)
    (ep : CryptoVerification.LibsignalSpqrV1.Epoch) (res : Except Error (BitVec 32 × List (BitVec 8)))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : Carbon.AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = ep ∧ rb.x8 = sretPtr ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x28 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x28 ∗ ChainOwn block selfPtr .full ch ∗ heap physAvail slotsAvail
  post := (chainSendKeyCallSpec F heap block selfPtr sretPtr ch ch' ep res
    physAvail slotsAvail physNeed slotsNeed stackNeed).post

theorem chainSendKeyResolvedSpec_frameX16 (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr sretPtr : BitVec 64) (ch ch' : Chain)
    (ep : CryptoVerification.LibsignalSpqrV1.Epoch) (res : Except Error (BitVec 32 × List (BitVec 8)))
    (pa sa pn sln sn : Nat) :
    (chainSendKeyResolvedSpec F heap block selfPtr sretPtr ch ch' ep res pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem chainSendKeyResolvedSpec_frameX30 (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr sretPtr : BitVec 64) (ch ch' : Chain)
    (ep : CryptoVerification.LibsignalSpqrV1.Epoch) (res : Except Error (BitVec 32 × List (BitVec 8)))
    (pa sa pn sln sn : Nat) :
    (chainSendKeyResolvedSpec F heap block selfPtr sretPtr ch ch' ep res pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem chain_send_key_resolved_ok {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {F : ShaCompress} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {selfPtr sretPtr : BitVec 64} {ch ch' : Chain} {ep : CryptoVerification.LibsignalSpqrV1.Epoch}
    {res : Except Error (BitVec 32 × List (BitVec 8))} {pa sa pn sln sn : Nat}
    (hm : match Chain.sendKey (spqrHkdfWith F) ch ep with
          | .ok (c1, out) => ch' = c1 ∧ res = .ok out
          | .error (.err e) => ch' = ch ∧ res = .error e
          | .error (.panic _) => False)
    (hok : Carbon.AbiCallOk onExit entry ctx
      (chainSendKeyCallSpec F heap block selfPtr sretPtr ch ch' ep res pa sa pn sln sn)) :
    Carbon.AbiCallOk onExit entry ctx
      (chainSendKeyResolvedSpec F heap block selfPtr sretPtr ch ch' ep res pa sa pn sln sn) :=
  Carbon.AbiCallOk.conseq (spec := chainSendKeyCallSpec F heap block selfPtr sretPtr ch ch' ep res pa sa pn sln sn)
    (Nat.le_refl _) (fun _ => by
      dsimp only [chainSendKeyResolvedSpec, chainSendKeyCallSpec]
      exact pure_sepConj_elim_left fun ⟨h0, h1, h8, ha, hb, hc, hd, hp, hs⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, h8, hm, ha, hb, hc, hd, hp, hs⟩ Entails.rfl)
    (fun _ _ => Entails.rfl) hok

set_option maxHeartbeats 400000 in
theorem step_into_pb_0ed8_to_0fa4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {B : CliSpqrSendBudgets} (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    {sretPtr stateHdrPtr nextPtr mkBufPtr : BitVec 64} {dqState dqTape : Dfrac}
    {stateBs tape msgKey chBs88 : List (BitVec 8)}
    {physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed calleeStack mkCap pa2 sa2 : Nat}
    {rb0 rPre : MachineRegs} {stPb : PqRatchetState} {sOut : V1Send spqrPolyApi (spqrAuthApi F)}
    {ch2 : Chain} {idx : BitVec 32}
    (hbok_out : BOkTight sOut.state)
    (hsp_eq : rPre.sp = rb0.sp - 0x1f80#64) (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hsimd : SimdCalleeSaved rb0 rPre)
    (hx0 : rPre.x0 = (rb0.sp - 0x1f80#64) + 0x1260#64) (hx8 : rPre.x8 = (rb0.sp - 0x1f80#64) + 0x1060#64)
    (hx19 : rPre.x19 = sretPtr) (hx22 : rPre.x22 = BitVec.ofNat 64 msgKey.length)
    (hx24 : rPre.x24 = BitVec.zeroExtend 64 idx) (hx26 : rPre.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx28 : rPre.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rPre.x29 = rb0.sp - 0x60#64)
    (hx21_or_x20 : rPre.x21 = vecNoneNicheWord ∨ rPre.x20 = 0#64)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (hcal_sn : sendChainCalleeStack m B ≤ calleeStack) (hch88 : chBs88.length = 88)
    (hmax2 : 112 * ch2.links.length ≤ MAX_MALLOC_REQ)
    (hmk_le : msgKey.length ≤ mkCap) (hmk_lt : mkCap < 2 ^ 63)
    (hmk_ne : mkBufPtr ≠ 0#64) (hmk_bnd : mkBufPtr.toNat + mkCap ≤ 2 ^ 64)
    (hres_ok : sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state = .ok
        { state := CryptoVerification.LibsignalSpqrV1.Proto.encodeState
            { versionNegotiation := stPb.versionNegotiation, chain := some ch2.intoPb,
              inner := some (.v1 sOut.state.into_pb) },
          msg := sOut.msg.serialize idx,
          key := if msgKey.isEmpty then none else some msgKey })
    (heq_send : (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 =
      sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state)
    (hout_lt : (CryptoVerification.LibsignalSpqrV1.Proto.encodeState
        { versionNegotiation := stPb.versionNegotiation, chain := some ch2.intoPb,
          inner := some (.v1 sOut.state.into_pb) }).length < 2 ^ 31)
    (hpa2_le : optAllocPhysCost (112 * ch2.links.length) +
      (B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed) ≤ pa2)
    (hsa2_le : optAllocSlotsCost (112 * ch2.links.length) +
      (B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed) ≤ sa2)
    (hpa2_rem : physAvail - physNeed ≤ pa2 - (optAllocPhysCost (112 * ch2.links.length) +
      (B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed)))
    (hsa2_rem : slotsAvail - slotsNeed ≤ sa2 - (optAllocSlotsCost (112 * ch2.links.length) +
      (B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed)))
    (hencode : ∀ (rbE : MachineRegs) (newPb : PqRatchetState) (v1Pb' : V1State) (o : Send) (mk : List (BitVec 8)),
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1004#64)
        (ctx ∗ SendEncodeAt1004 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed
          calleeStack rb0 rbE newPb v1Pb' o mk)
        (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0ed8#64)
      (ctx ∗ regsOwn rPre ∗ StackBelow sp calleeStack ∗
        ptsToUninit sp 0x08 ∗ ptsTo (sp + 0x08#64) .full (leBytes64 mkBufPtr) ∗
        ptsToUninit (sp + 0x10#64) 0x18 ∗ ptsTo (sp + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 mkCap)) ∗
        (if mkCap = 0 then emp else ptsTo mkBufPtr .full msgKey ∗
          ptsToUninit (mkBufPtr + BitVec.ofNat 64 msgKey.length) (mkCap - msgKey.length) ∗ m.Block mkBufPtr mkCap) ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        ChainSlotAt0x60 m.Block sp rPre.x23 ∗ ptsToUninit (sp + 0xb0#64) 0xe0 ∗
        StatesOwn m.Block (sp + 0x190#64) .full sOut.state ∗ ptsToUninit (sp + 0x530#64) 0x60 ∗
        ptsTo (sp + 0x590#64) .full (chBs88.take 16) ∗ ptsTo (sp + 0x5a0#64) .full ((chBs88.drop 16).take 16) ∗
        ptsTo (sp + 0x5b0#64) .full ((chBs88.drop 32).take 16) ∗ ptsTo (sp + 0x5c0#64) .full ((chBs88.drop 48).take 16) ∗
        ptsTo (sp + 0x5d0#64) .full ((chBs88.drop 64).take 16) ∗ ptsTo (sp + 0x5e0#64) .full (chBs88.drop 80) ∗
        ptsToUninit (sp + 0x5e8#64) (0xd90 - 0x5e8) ∗
        ptsToUninit (sp + 0xd90#64) 16 ∗ ptsToUninit (sp + 0xda0#64) 16 ∗ ptsToUninit (sp + 0xdb0#64) 16 ∗
        ptsToUninit (sp + 0xdc0#64) 16 ∗ ptsToUninit (sp + 0xdd0#64) 8 ∗
        ptsToUninit (sp + 0xdd8#64) (0x1060 - 0xdd8) ∗ ptsToUninit (sp + 0x1060#64) 0x50 ∗
        ptsToUninit (sp + 0x10b0#64) (0x1260 - 0x10b0) ∗ ChainOwn m.Block (sp + 0x1260#64) .full ch2 ∗
        ptsToUninit (sp + 0x12b8#64) (0x1d70 - 0x12b8) ∗ MessageOwn (sp + 0x1d70#64) .full sOut.msg ∗
        ptsToUninit (sp + 0x1da0#64) (0x1f20 - 0x1da0) ∗ SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
        ptsToUninit sretPtr 0x48 ∗ RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
          (spqrSendTapeAfter F K stateBs tape) ∗ m.Heap pa2 sa2)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  dsimp only; set sp := rb0.sp - 0x1f80#64
  have hcode := ctx_spqr_send_code hctx
  have hven258 := shiftAtomPl_no_veneers (parentId := spqrSendCoinsAtom.id)
    (subId := chainSub0c80Atom.id) (startOff := 0x0c80) hpl.no_veneers chainSub0c80Atom.id 0x258
  let plSub := shiftAtomPl pl spqrSendCoinsAtom.id chainSub0c80Atom.id 0x0c80
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsn := sendChainCalleeStack_bounds hcal_sn
  have hipb_sn : 352 + m.mallocStackNeed + m.freeStackNeed ≤ calleeStack := hsn.2.1
  have h1260_al : (sp + 0x1260#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
  have h1260_58 : (sp + 0x1260#64).toNat + 0x58 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h1060_al : (sp + 0x1060#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
  have h1060_50 : (sp + 0x1060#64).toNat + 0x50 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hip_phys : optAllocPhysCost (112 * ch2.links.length) ≤ pa2 := by omega
  have hip_slots : optAllocSlotsCost (112 * ch2.links.length) ≤ sa2 := by omega
  have hrPre : regsOwn rPre = regsOwn { rPre with sp := sp, x0 := sp + 0x1260#64, x8 := sp + 0x1060#64 } := by
    congr 1; cases rPre; dsimp only at hsp_eq hx0 hx8 ⊢; subst hsp_eq hx0 hx8; rfl
  rw [hrPre]
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  refine reaches_with_subAtom chainSub0c80Atom 0x0c80 0x258 hcode chainSub0c80Atom_ok rfl fun _ => ?_
  sym_call (liftSymOk chainSub0c80Atom 0x0c80 (deps.chain_into_pb_ok (sp + 0x1260#64) (sp + 0x1060#64) ch2 pa2 sa2))
  have hcs_ip : Carbon.CalleeSavedPreserved _ _ := ‹_›
  have hsimd3 := simdCalleeSaved_step hsimd hcs_ip
  sym_bind_regs rIp
  rw [regsOwn_set_sp_x28 rIp sp (sp + 0x1060#64) (by dsimp [rIp]) (by dsimp [rIp]; exact hx28)]
  refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
    (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
    (chainPBOwn_unpack_split m.Block (sp + 0x1060#64) ch2.intoPb h1060_50) ?_
  refine reaches_sub_pull (CodeAtomLoaded chainSub0c80Atom plSub) ctx (∃ₛ x25w tail72 Htail, _)
    (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun x25w => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun tail72 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun Htail => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨htail72, hx25_ne, hpackOptCpb⟩ => ?_
  rw [show (sp + 0x1060#64) + 8#64 = sp + 0x1068#64 by bv_omega, split_72_slices (sp + 0x1068#64) htail72]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
    (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x288; sym_step
  refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0fa4#64
    (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
    (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
  sym_bind_regs rTail
  refine reaches_forget_ptsTo (sp + 0x590#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hch88]) ?_
  refine reaches_forget_ptsTo (sp + 0x5a0#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hch88]) ?_
  refine reaches_forget_ptsTo (sp + 0x5b0#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hch88]) ?_
  refine reaches_forget_ptsTo (sp + 0x5c0#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hch88]) ?_
  refine reaches_forget_ptsTo (sp + 0x5d0#64) 16 (by sep_frame; exact Entails.rfl) (by simp [hch88]) ?_
  refine reaches_forget_ptsTo (sp + 0x5e0#64) 8 (by sep_frame; exact Entails.rfl) (by simp [hch88]) ?_
  refine reaches_forget_u64 (sp + 0x1060#64) x25w (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (sp + 0x1068#64) 16 (by sep_frame; exact Entails.rfl) (by simp [htail72]) ?_
  refine reaches_forget_ptsTo (sp + 0x1078#64) 16 (by sep_frame; exact Entails.rfl) (by simp [htail72]) ?_
  refine reaches_forget_ptsTo (sp + 0x1088#64) 16 (by sep_frame; exact Entails.rfl) (by simp [htail72]) ?_
  refine reaches_forget_ptsTo (sp + 0x1098#64) 16 (by sep_frame; exact Entails.rfl) (by simp [htail72]) ?_
  refine reaches_forget_ptsTo (sp + 0x10a8#64) 8 (by sep_frame; exact Entails.rfl) (by simp [htail72]) ?_
  have hpackSplitCpb :
      (ptsTo (sp + 0xd90#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice (tail72.take 16) 0 16) 0)) ∗
       ptsTo (sp + 0xda0#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice ((tail72.drop 16).take 16) 0 16) 0)) ∗
       ptsTo (sp + 0xdb0#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice ((tail72.drop 32).take 16) 0 16) 0)) ∗
       ptsTo (sp + 0xdc0#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice ((tail72.drop 48).take 16) 0 16) 0)) ∗
       ptsTo (sp + 0xdd0#64) .full (leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice (tail72.drop 64) 0 8) 0)) ∗ Htail) ⊢
      SplitOptChainPBOwn m.Block rTail.x25 (sp + 0xd90#64) (some ch2.intoPb) := by
    rw [leBytes128_readSlice_exact (by simp [htail72]), leBytes128_readSlice_exact (by simp [htail72]),
        leBytes128_readSlice_exact (by simp [htail72]), leBytes128_readSlice_exact (by simp [htail72]),
        leBytes64_readSlice_exact (by simp [htail72])]
    have hs := (split_72_slices (sp + 0xd90#64) htail72).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs
    have hx25T : rTail.x25 = x25w := rfl
    rw [hx25T]; unfold SplitOptChainPBOwn
    refine Entails.trans ?_ (sepExists_intro _ tail72); refine Entails.trans ?_ (sepExists_intro _ Htail)
    exact pure_sepConj_intro_left ⟨htail72, ⟨fun h => False.elim (hx25_ne h), fun h => by cases h⟩, hpackOptCpb⟩
      (by sep_rw [Entails.of_eq hs]; sep_perm)
  refine reaches_entails_at _ _ (by sep_frame; exact Entails.rfl) hpackSplitCpb ?_
  have hx22T : rTail.x22 = BitVec.ofNat 64 msgKey.length := by dsimp [rTail, rIp]; exact hx22
  have hpackMk :
      (ptsTo (sp + 0x08#64) .full (leBytes64 mkBufPtr) ∗
       ptsTo (sp + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 mkCap)) ∗
       (if mkCap = 0 then emp else ptsTo mkBufPtr .full msgKey ∗
          ptsToUninit (mkBufPtr + BitVec.ofNat 64 msgKey.length) (mkCap - msgKey.length) ∗ m.Block mkBufPtr mkCap)) ⊢
      SplitMsgKeyVecOwn m.Block (sp + 0x08#64) (sp + 0x28#64) rTail.x22 msgKey := by
    unfold SplitMsgKeyVecOwn
    refine Entails.trans ?_ (sepExists_intro _ mkCap); refine Entails.trans ?_ (sepExists_intro _ mkBufPtr)
    exact pure_sepConj_intro_left ⟨hmk_le, hmk_lt, hx22T, hmk_ne, hmk_bnd⟩ (by sep_perm)
  refine reaches_entails_at _ _ (by sep_frame; exact Entails.rfl) hpackMk ?_
  have hm530 : ptsToUninit (sp + 0x530#64) (0xd90 - 0x530) =
      (ptsToUninit (sp + 0x530#64) 0x60 ∗ ptsToUninit (sp + 0x590#64) 16 ∗ ptsToUninit (sp + 0x5a0#64) 16 ∗
       ptsToUninit (sp + 0x5b0#64) 16 ∗ ptsToUninit (sp + 0x5c0#64) 16 ∗ ptsToUninit (sp + 0x5d0#64) 16 ∗
       ptsToUninit (sp + 0x5e0#64) 8 ∗ ptsToUninit (sp + 0x5e8#64) (0xd90 - 0x5e8)) := by
    rw [show (0xd90 - 0x530 : Nat) = 0x60 + (16 + (16 + (16 + (16 + (16 + (8 + (0xd90 - 0x5e8))))))) from rfl]
    (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hmdd8 : ptsToUninit (sp + 0xdd8#64) (0x1d70 - 0xdd8) =
      (ptsToUninit (sp + 0xdd8#64) (0x1060 - 0xdd8) ∗ ptsToUninit (sp + 0x1060#64) 8 ∗
       ptsToUninit (sp + 0x1068#64) 16 ∗ ptsToUninit (sp + 0x1078#64) 16 ∗ ptsToUninit (sp + 0x1088#64) 16 ∗
       ptsToUninit (sp + 0x1098#64) 16 ∗ ptsToUninit (sp + 0x10a8#64) 8 ∗
       ptsToUninit (sp + 0x10b0#64) (0x1260 - 0x10b0) ∗ ptsToUninit (sp + 0x1260#64) 0x58 ∗
       ptsToUninit (sp + 0x12b8#64) (0x1d70 - 0x12b8)) := by
    rw [show (0x1d70 - 0xdd8 : Nat) = (0x1060 - 0xdd8) + (8 + (16 + (16 + (16 + (16 +
          (8 + ((0x1260 - 0x10b0) + (0x58 + (0x1d70 - 0x12b8))))))))) from rfl]
    (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hx23T : rTail.x23 = rPre.x23 := by dsimp [rTail, rIp]
  have hx21_20T : rTail.x21 = vecNoneNicheWord ∨ rTail.x20 = 0#64 := by dsimp [rTail, rIp]; exact hx21_or_x20
  have hx24T : rTail.x24.truncate 32 = idx := by
    have h24 : rTail.x24 = BitVec.zeroExtend 64 idx := by dsimp [rTail, rIp]; exact hx24
    rw [h24]; simp
  refine Reaches.mono_pre ?_
    (send_serialize_0fa4_ok deps hpl hctx hrt_ctx sretPtr stateHdrPtr nextPtr dqState dqTape
      stateBs tape msgKey physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed
      calleeStack (pa2 - optAllocPhysCost (112 * ch2.links.length))
      (sa2 - optAllocSlotsCost (112 * ch2.links.length))
      rb0 rTail stPb (some ch2.intoPb) sOut idx hbok_out rfl hsp0_al hsp0_bnd (by dsimp [rTail]; exact hsimd3)
      (by dsimp [rTail, rIp]; exact hx19) hx24T (by dsimp [rTail, rIp]; exact hx26) rfl
      (by dsimp [rTail, rIp]; exact hx29) hx21_20T hsret_al hsret_bnd
      hsn.2.2.2.2.2.2.2.2.1 hsn.2.2.2.2.2.2.2.2.2 (by omega) (by omega) (by omega) (by omega)
      (heq_send.trans hres_ok) hout_lt hencode)
  dsimp only [sp] at hm530 hmdd8 ⊢; rw [hx23T, hm530, hmdd8]; sep_perm

end LibsignalBinary.Proofs.Cli.SpqrSendChain3
