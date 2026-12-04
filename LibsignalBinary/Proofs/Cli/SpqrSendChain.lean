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
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainPure -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.SpqrSendOwn
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import LibsignalBinary.Proofs.Cli.SpqrSendStateDrop
import LibsignalBinary.Proofs.Cli.SpqrSendChainLayout
import LibsignalBinary.Proofs.Cli.SpqrSendChainCleanup
import LibsignalBinary.Proofs.Cli.SpqrSendChainRingCleanup
import LibsignalBinary.Proofs.Cli.SpqrSendChain1
import LibsignalBinary.Proofs.Cli.SpqrSendChain3
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom

/-!
# `spqr::send::<Coins>` Chain Update Closure (`0x0c00..0x1004`, `Cli.SpqrSendChain`)

Closes the full `SendChainAt0c00` cut-point (`0-sorry`) across Stage 2 (`0x0d60..0x0fa4`:
optional `Chain::add_epoch`, `Chain::send_key`, `Chain::into_pb`), ring-buffer error cleanup,
and `SpqrSendChain3.step_0c00_to_0d60_ok` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendChain

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs ptsTo ptsToU64
  ptsToUninit regsOwn StackBelow Reaches sepConj_assoc sepConj_comm
  sepExists_sepConj_left)
open Carbon.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem Error Chain
  PqRatchetState V1State V1Send Send spqrPolyApi spqrAuthApi spqrDeps
  spqrHkdfWith pqRatchetStateToPb sendAfterStates send)
open CryptoVerification.SpqrV1Sync.SendTotal (BOkTight)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn ChainOwn
  OptVersionNegotiationPBOwn EpochSecretOwn MessageOwn SendKeyResultOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (StatesOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad spqrSendTapeAfter
  optAllocPhysCost optAllocSlotsCost
  chainAddEpochCallSpec_frameX16 chainAddEpochCallSpec_frameX30)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets CliSpqrSendExtDeps spqrSendNextPtrAfter)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (relocatable_chainOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (DeallocOk reaches_forget_ptsTo)
open LibsignalBinary.Proofs.Cli.SpqrSendStateDrop (send_drop_exit_11fc_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (SimdCalleeSaved SavedCalleeRegsOwn
  ChainSlotAt0x60 SendExitPost SendDropExitAt11fc SendEncodeAt1004 SendChainAt0c00)
open LibsignalBinary.Proofs.Cli.SpqrSendChainPure (Chain1Reached
  addEpoch_ok_of_chain0 sendKey_step_of_chain1 sendAfterChain0Cost sendChainPhysNeed
  sendChainSlotsNeed sendChainCalleeStack sendChainCalleeStack_bounds ofNat64_ne_niche)
open LibsignalBinary.Proofs.Cli.SpqrSendChainLayout (ctx_spqr_send_code dealloc_ctx_ok
  leBytes128_word128_exact OptEsMovedRest optEsMoved_to_epochSecretOwn reaches_forget_messageOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendChainCleanup (reaches_pull reaches_to_ctx_regs
  reaches_entails_at simdCalleeSaved_step)
open LibsignalBinary.Proofs.Cli.SpqrSendChainRingCleanup (cleanup_send_key_err_0d9c_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendChain1 (SendChainAt0d60
  chainSub0c80Atom chainSub0c80Atom_ok reaches_to_subCtx reaches_sub_pull
  reaches_sub_entails reaches_sub_forget_ptsTo reaches_sub_forget_u64 reaches_exit_sub
  add_one_eq_zero_iff_niche leBytes128_readSlice_exact leBytes64_readSlice_exact
  ptsToU64_zero_eq_u32_pair split_88_slices)
open LibsignalBinary.Proofs.Cli.SpqrSendChain3 (regsOwn_set_sp regsOwn_set_sp_pstate
  step_0c00_to_0d60_ok sendAfterChain1Cost
  chainSendKeyResolvedSpec_frameX16 chainSendKeyResolvedSpec_frameX30
  chain_send_key_resolved_ok step_into_pb_0ed8_to_0fa4_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl
  shiftAtomPl_atomAddr_self shiftAtomPl_no_veneers liftSymOk reaches_with_subAtom)

attribute [local irreducible]
  CliSpqrSendLoadedCtx coinsTapePad spqrSendTapeAfter spqrSendNextPtrAfter
  send sendAfterStates pqRatchetStateToPb
set_option maxRecDepth 100000

attribute [local simp]
  chainAddEpochCallSpec_frameX16 chainAddEpochCallSpec_frameX30
  chainSendKeyResolvedSpec_frameX16 chainSendKeyResolvedSpec_frameX30

/-! ## 1. Stage 2 (`0x0d60..0x0fa4`: `Chain::add_epoch`, `Chain::send_key`, `Chain::into_pb`) -/

set_option maxHeartbeats 400000 in
private theorem step_send_key_ok_0d9c_to_0fa4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {B : CliSpqrSendBudgets} (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    {sretPtr stateHdrPtr nextPtr : BitVec 64} {dqState dqTape : Dfrac} {stateBs tape msgKey : List (BitVec 8)}
    {physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed calleeStack pa2 sa2 : Nat}
    {rb0 rSk : MachineRegs} {stPb : PqRatchetState} {sOut : V1Send spqrPolyApi (spqrAuthApi F)}
    {ch2 : Chain} {idx : BitVec 32}
    (hbok_out : BOkTight sOut.state)
    (hsp_eq : rSk.sp = rb0.sp - 0x1f80#64) (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hsimd : SimdCalleeSaved rb0 rSk)
    (hx19 : rSk.x19 = sretPtr) (hx26 : rSk.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx28 : rSk.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : rSk.x29 = rb0.sp - 0x60#64)
    (hx21_or_x20 : rSk.x21 = vecNoneNicheWord ∨ rSk.x20 = 0#64)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (hcal_sn : sendChainCalleeStack m B ≤ calleeStack)
    (hmax2 : 112 * ch2.links.length ≤ MAX_MALLOC_REQ)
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
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0d9c#64)
      (ctx ∗ regsOwn rSk ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x30 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        ChainSlotAt0x60 m.Block sp rSk.x23 ∗ ptsToUninit (sp + 0xb0#64) 0xe0 ∗
        StatesOwn m.Block (sp + 0x190#64) .full sOut.state ∗ ptsToUninit (sp + 0x530#64) 0x60 ∗
        ChainOwn m.Block (sp + 0x590#64) .full ch2 ∗ ptsToUninit (sp + 0x5e8#64) (0x1260 - 0x5e8) ∗
        SendKeyResultOwn m.Block (sp + 0x1260#64) .full (.ok (idx, msgKey)) ∗
        ptsToUninit (sp + 0x1288#64) (0x1d70 - 0x1288) ∗ MessageOwn (sp + 0x1d70#64) .full sOut.msg ∗
        ptsToUninit (sp + 0x1da0#64) (0x1f20 - 0x1da0) ∗ SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
        ptsToUninit sretPtr 0x48 ∗ RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
          (spqrSendTapeAfter F K stateBs tape) ∗ m.Heap pa2 sa2)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  dsimp only; set sp := rb0.sp - 0x1f80#64
  have hcode := ctx_spqr_send_code hctx
  let plSub := shiftAtomPl pl spqrSendCoinsAtom.id chainSub0c80Atom.id 0x0c80
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have h590_bnd : (sp + 0x590#64).toNat + 0x58 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h1260_58 : (sp + 0x1260#64).toNat + 0x58 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  rw [regsOwn_set_sp rSk sp hsp_eq]
  refine reaches_pull (SendKeyResultOwn m.Block (sp + 0x1260#64) .full (.ok (idx, msgKey)))
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [SendKeyResultOwn]
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun pad4 => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, hpad4⟩ => ?_
  refine reaches_entails_at (SpqrByteVecOwn m.Block ((sp + 0x1260#64) + 0x10#64) .full msgKey) _
    (by sep_frame; exact Entails.rfl)
    (by dsimp only [SpqrByteVecOwn, RustVecU8Own]; simp only [↓reduceIte]; exact Entails.rfl) ?_
  refine reaches_pull (∃ₛ mkCap mkBufPtr, _) (by sep_frame; exact Entails.rfl) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun mkCap => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun mkBufPtr => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, hmk_le, hmk_lt, hmk_ne, hmk_bnd⟩ => ?_
  rw [ptsToU64_zero_eq_u32_pair (sp + 0x1260#64)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_entails_at _ _ (by sep_frame; exact Entails.rfl)
    (relocatable_chainOwn m.Block ch2 (sp + 0x590#64) h590_bnd) ?_
  refine reaches_pull (∃ₛ chBs88 Hch2, _) (by sep_frame; exact Entails.rfl) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun chBs88 => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun Hch2 => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hch88, hpackCh2⟩ => ?_
  rw [split_88_slices (sp + 0x590#64) hch88]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsp0_split : ptsToUninit sp 0x30 =
      (ptsToUninit sp 0x08 ∗ ptsToUninit (sp + 0x08#64) 8 ∗ ptsToUninit (sp + 0x10#64) 0x18 ∗ ptsToUninit (sp + 0x28#64) 8) := by
    rw [show (0x30 : Nat) = 0x08 + (8 + (0x18 + 8)) from rfl]
    (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have h5e8_split : ptsToUninit (sp + 0x5e8#64) (0x1260 - 0x5e8) =
      (ptsToUninit (sp + 0x5e8#64) (0xd90 - 0x5e8) ∗ ptsToUninit (sp + 0xd90#64) 16 ∗ ptsToUninit (sp + 0xda0#64) 16 ∗
       ptsToUninit (sp + 0xdb0#64) 16 ∗ ptsToUninit (sp + 0xdc0#64) 16 ∗ ptsToUninit (sp + 0xdd0#64) 8 ∗
       ptsToUninit (sp + 0xdd8#64) (0x1060 - 0xdd8) ∗ ptsToUninit (sp + 0x1060#64) 0x50 ∗
       ptsToUninit (sp + 0x10b0#64) (0x1260 - 0x10b0)) := by
    rw [show (0x1260 - 0x5e8 : Nat) = (0xd90 - 0x5e8) + (16 + (16 + (16 + (16 + (8 +
          ((0x1060 - 0xdd8) + (0x50 + (0x1260 - 0x10b0)))))))) from rfl]
    (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have h1288_split : ptsToUninit (sp + 0x1288#64) (0x1d70 - 0x1288) =
      (ptsToUninit (sp + 0x1288#64) 8 ∗ ptsToUninit (sp + 0x1290#64) 16 ∗ ptsToUninit (sp + 0x12a0#64) 16 ∗
       ptsToUninit (sp + 0x12b0#64) 8 ∗ ptsToUninit (sp + 0x12b8#64) (0x1d70 - 0x12b8)) := by
    rw [show (0x1d70 - 0x1288 : Nat) = 8 + (16 + (16 + (8 + (0x1d70 - 0x12b8)))) from rfl]
    (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  rw [hsp0_split, h5e8_split, h1288_split]
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  refine reaches_with_subAtom chainSub0c80Atom 0x0c80 0x11c hcode chainSub0c80Atom_ok rfl fun _ => ?_
  sym_steps to 0x124; sym_branch _htbz; sym_steps to 0x228
  refine reaches_sub_forget_u64 (CodeAtomLoaded chainSub0c80Atom plSub) ctx (sp + 0x1280#64) (BitVec.ofNat 64 msgKey.length)
    (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
  have hm1280 : (ptsToUninit (sp + 0x1280#64) 8 ∗ ptsToUninit (sp + 0x1288#64) 8) = ptsToUninit (sp + 0x1280#64) 16 := by
    symm; rw [show (16 : Nat) = 8 + 8 from rfl, Carbon.ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl
  refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
    (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) (Entails.of_eq hm1280) ?_
  refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
    (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x250
  refine reaches_sub_forget_ptsTo (CodeAtomLoaded chainSub0c80Atom plSub) ctx (sp + 0x1260#64) 4 (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_sub_forget_ptsTo (CodeAtomLoaded chainSub0c80Atom plSub) ctx (sp + 0x1264#64) 4 (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_sub_forget_ptsTo (CodeAtomLoaded chainSub0c80Atom plSub) ctx (sp + 0x1268#64) 4 (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_sub_forget_ptsTo (CodeAtomLoaded chainSub0c80Atom plSub) ctx (sp + 0x126c#64) 4 (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) hpad4 ?_
  refine reaches_sub_forget_u64 (CodeAtomLoaded chainSub0c80Atom plSub) ctx (sp + 0x1270#64) (BitVec.ofNat 64 mkCap) (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
  refine reaches_sub_forget_u64 (CodeAtomLoaded chainSub0c80Atom plSub) ctx (sp + 0x1278#64) mkBufPtr (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
  have hm1260 : (ptsToUninit (sp + 0x1260#64) 4 ∗ ptsToUninit (sp + 0x1264#64) 4 ∗
      ptsToUninit (sp + 0x1268#64) 4 ∗ ptsToUninit (sp + 0x126c#64) 4) = ptsToUninit (sp + 0x1260#64) 16 := by
    symm; rw [show (16 : Nat) = 4 + (4 + (4 + 4)) from rfl]
    (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hm1270 : (ptsToUninit (sp + 0x1270#64) 8 ∗ ptsToUninit (sp + 0x1278#64) 8) = ptsToUninit (sp + 0x1270#64) 16 := by
    symm; rw [show (16 : Nat) = 8 + 8 from rfl, Carbon.ptsToUninit_add (by decide)]; simp only [BitVec.add_assoc]; rfl
  refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
    (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) (Entails.of_eq hm1260) ?_
  refine reaches_sub_entails (CodeAtomLoaded chainSub0c80Atom plSub) ctx
    (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) (Entails.of_eq hm1270) ?_
  refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
    (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x258
  refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0ed8#64
    (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
    (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
  sym_bind_regs rPre
  have hpack1260 :
      (ptsTo (sp + 0x1260#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice (chBs88.take 16) 0 16) 0)) ∗
       ptsTo (sp + 0x1270#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice ((chBs88.drop 16).take 16) 0 16) 0)) ∗
       ptsTo (sp + 0x1280#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice ((chBs88.drop 32).take 16) 0 16) 0)) ∗
       ptsTo (sp + 0x1290#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice ((chBs88.drop 48).take 16) 0 16) 0)) ∗
       ptsTo (sp + 0x12a0#64) .full (leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice ((chBs88.drop 64).take 16) 0 16) 0)) ∗
       ptsTo (sp + 0x12b0#64) .full (leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice (chBs88.drop 80) 0 8) 0)) ∗ Hch2) ⊢
      ChainOwn m.Block (sp + 0x1260#64) .full ch2 := by
    rw [leBytes128_readSlice_exact (by simp [hch88]), leBytes128_readSlice_exact (by simp [hch88]),
        leBytes128_readSlice_exact (by simp [hch88]), leBytes128_readSlice_exact (by simp [hch88]),
        leBytes128_readSlice_exact (by simp [hch88]), leBytes64_readSlice_exact (by simp [hch88])]
    have hs := (split_88_slices (sp + 0x1260#64) hch88).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs
    exact Entails.trans (by sep_rw [Entails.of_eq hs]; sep_perm) (hpackCh2 (sp + 0x1260#64) h1260_58)
  refine reaches_entails_at _ _ (by sep_frame; exact Entails.rfl) hpack1260 ?_
  refine Reaches.mono_pre ?_
    (step_into_pb_0ed8_to_0fa4_ok (rPre := rPre) (mkBufPtr := mkBufPtr) (chBs88 := chBs88) (mkCap := mkCap) (pa2 := pa2) (sa2 := sa2)
      deps hpl hctx hrt_ctx hbok_out rfl hsp0_al hsp0_bnd (by dsimp [rPre]; exact hsimd)
      rfl rfl (by dsimp [rPre]; exact hx19) rfl rfl (by dsimp [rPre]; exact hx26)
      (by dsimp [rPre]; exact hx28) (by dsimp [rPre]; exact hx29)
      (by dsimp [rPre]; exact hx21_or_x20) hsret_al hsret_bnd hcal_sn hch88 hmax2
      hmk_le hmk_lt hmk_ne hmk_bnd hres_ok heq_send hout_lt
      hpa2_le hsa2_le hpa2_rem hsa2_rem hencode)
  have hx23P : rPre.x23 = rSk.x23 := rfl
  dsimp only [sp]; rw [hx23P]; sep_perm

set_option maxHeartbeats 400000 in
private theorem step_0d84_to_0fa4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {B : CliSpqrSendBudgets} (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hdealloc : DeallocOk pl ctx m m.freeStackNeed)
    {sretPtr stateHdrPtr nextPtr : BitVec 64} {dqState dqTape : Dfrac} {stateBs tape : List (BitVec 8)}
    {physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed calleeStack pa1 sa1 : Nat}
    {rb0 r1 : MachineRegs} {stPb : PqRatchetState} {sOut : V1Send spqrPolyApi (spqrAuthApi F)} {ch1 : Chain}
    (hbok_out : BOkTight sOut.state)
    (hsp_eq : r1.sp = rb0.sp - 0x1f80#64) (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hsimd : SimdCalleeSaved rb0 r1)
    (hx19 : r1.x19 = sretPtr) (hx22 : r1.x22 = sOut.msg.epoch)
    (hx26 : r1.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx28 : r1.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64) (hx29 : r1.x29 = rb0.sp - 0x60#64)
    (hx21_or_x20 : r1.x21 = vecNoneNicheWord ∨ r1.x20 = 0#64)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (hcal_sn : sendChainCalleeStack m B ≤ calleeStack)
    (hc1 : Chain1Reached F stPb sOut.key ch1) (hmax1 : 112 * ch1.links.length ≤ MAX_MALLOC_REQ)
    (heq_send : (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 =
      sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state)
    (hnp : ∀ p, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state ≠ .error (.panic p))
    (hout_len : ∀ out, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state = .ok out → out.state.length < 2 ^ 31)
    (hpa1_le : sendAfterChain1Cost F B.chainSendKeyPhys optAllocPhysCost
      (B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed) sOut ch1 ≤ pa1)
    (hsa1_le : sendAfterChain1Cost F B.chainSendKeySlots optAllocSlotsCost
      (B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed) sOut ch1 ≤ sa1)
    (hpa1_rem : physAvail - physNeed ≤ pa1 - sendAfterChain1Cost F B.chainSendKeyPhys optAllocPhysCost
      (B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed) sOut ch1)
    (hsa1_rem : slotsAvail - slotsNeed ≤ sa1 - sendAfterChain1Cost F B.chainSendKeySlots optAllocSlotsCost
      (B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed) sOut ch1)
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
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0d84#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x30 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        ChainSlotAt0x60 m.Block sp r1.x23 ∗ ptsToUninit (sp + 0xb0#64) 0xe0 ∗
        StatesOwn m.Block (sp + 0x190#64) .full sOut.state ∗ ptsToUninit (sp + 0x530#64) 0x60 ∗
        ChainOwn m.Block (sp + 0x590#64) .full ch1 ∗ ptsToUninit (sp + 0x5e8#64) (0x1d70 - 0x5e8) ∗
        MessageOwn (sp + 0x1d70#64) .full sOut.msg ∗ ptsToUninit (sp + 0x1da0#64) (0x1f20 - 0x1da0) ∗
        SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗ ptsToUninit sretPtr 0x48 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
          (spqrSendTapeAfter F K stateBs tape) ∗ m.Heap pa1 sa1)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  dsimp only; set sp := rb0.sp - 0x1f80#64
  have hcode := ctx_spqr_send_code hctx
  have hven118 := shiftAtomPl_no_veneers (parentId := spqrSendCoinsAtom.id)
    (subId := chainSub0c80Atom.id) (startOff := 0x0c80) hpl.no_veneers chainSub0c80Atom.id 0x118
  let plSub := shiftAtomPl pl spqrSendCoinsAtom.id chainSub0c80Atom.id 0x0c80
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have hsn := sendChainCalleeStack_bounds hcal_sn
  have hsk_sn : B.chainSendKeyStack ≤ calleeStack := hsn.2.2.2.2.2.2.2.1
  have h590_al : (sp + 0x590#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
  have h590_bnd : (sp + 0x590#64).toNat + 0x58 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h1260_al : (sp + 0x1260#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
  have h1260_28 : (sp + 0x1260#64).toNat + 0x28 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h1260_58 : (sp + 0x1260#64).toNat + 0x58 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have ⟨hep, hsk_cases⟩ := sendKey_step_of_chain1 hc1 hnp
  have hsk_phys : B.chainSendKeyPhys ≤ pa1 := by unfold sendAfterChain1Cost at hpa1_le; omega
  have hsk_slots : B.chainSendKeySlots ≤ sa1 := by unfold sendAfterChain1Cost at hsa1_le; omega
  have hsplit5e8 : ptsToUninit (sp + 0x5e8#64) (0x1d70 - 0x5e8) =
      (ptsToUninit (sp + 0x5e8#64) (0x1260 - 0x5e8) ∗ ptsToUninit (sp + 0x1260#64) 0x28 ∗
       ptsToUninit (sp + 0x1288#64) (0x1d70 - 0x1288)) := by
    rw [show (0x1d70 - 0x5e8 : Nat) = (0x1260 - 0x5e8) + (0x28 + (0x1d70 - 0x1288)) from rfl]
    (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hr1 : regsOwn r1 = regsOwn { r1 with sp := sp, x22 := sOut.msg.epoch } := by
    congr 1; cases r1; dsimp only at hsp_eq hx22 ⊢; subst hsp_eq hx22; rfl
  rw [hr1, hsplit5e8]
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  refine reaches_with_subAtom chainSub0c80Atom 0x0c80 0x104 hcode chainSub0c80Atom_ok rfl fun _ => ?_
  sym_branch hcbz
  · exfalso; exact hep (eq_of_beq (by simpa using hcbz))
  · sym_steps to 0x118
    rcases hsk_cases with ⟨err, hsk_err, hres_err⟩ | ⟨ch2, idx, msgKey, hsk_ok, hlen_le, hres_ok⟩
    · have hsk_m : (match Chain.sendKey (spqrHkdfWith F) ch1 (sOut.msg.epoch - 1#64) with
          | .ok (c1, out) => ch1 = c1 ∧ (Except.error err : Except Error (BitVec 32 × List (BitVec 8))) = .ok out
          | .error (.err e) => ch1 = ch1 ∧ (Except.error err : Except Error (BitVec 32 × List (BitVec 8))) = .error e
          | .error (.panic _) => False) := by rw [hsk_err]; exact ⟨rfl, rfl⟩
      sym_call (liftSymOk chainSub0c80Atom 0x0c80 (chain_send_key_resolved_ok hsk_m
        (deps.chain_send_key_ok (sp + 0x590#64) (sp + 0x1260#64) ch1 ch1 (sOut.msg.epoch - 1#64) (.error err) pa1 sa1)))
      have hsimd2 := simdCalleeSaved_step hsimd ‹Carbon.CalleeSavedPreserved _ _›
      refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0d9c#64
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
        (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
      simp only [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right]
      refine Reaches.exists_left fun pa2 => ?_; refine Reaches.exists_left fun sa2 => ?_
      refine reaches_pull ⌜pa1 - B.chainSendKeyPhys ≤ pa2 ∧ sa1 - B.chainSendKeySlots ≤ sa2⌝
        (by sep_frame; exact Entails.rfl) ?_
      refine Reaches.pure_left fun ⟨hpa2, hsa2⟩ => ?_
      sym_bind_regs rSk
      refine reaches_forget_messageOwn (sp + 0x1d70#64) sOut.msg (by sep_frame; exact Entails.rfl) ?_
      have hm1288 : ptsToUninit (sp + 0x1288#64) (0x1f20 - 0x1288) =
          (ptsToUninit (sp + 0x1288#64) (0x1d70 - 0x1288) ∗ ptsToUninit (sp + 0x1d70#64) 0x30 ∗
           ptsToUninit (sp + 0x1da0#64) (0x1f20 - 0x1da0)) := by
        rw [show (0x1f20 - 0x1288 : Nat) = (0x1d70 - 0x1288) + (0x30 + (0x1f20 - 0x1da0)) from rfl]
        (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
      have hcost_sk : sendAfterChain1Cost F B.chainSendKeyPhys optAllocPhysCost
            (B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed) sOut ch1 = B.chainSendKeyPhys ∧
          sendAfterChain1Cost F B.chainSendKeySlots optAllocSlotsCost
            (B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed) sOut ch1 = B.chainSendKeySlots := by
        simp [sendAfterChain1Cost, hsk_err]
      have hx23_sk : rSk.x23 = r1.x23 := rfl
      refine Reaches.mono_pre ?_
        (cleanup_send_key_err_0d9c_ok hpl hctx hdealloc sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack pa2 sa2
          rb0 rSk stPb sOut.state ch1 err (by dsimp [rSk]) hsp0_al hsp0_bnd hsimd2
          (by dsimp [rSk]; exact hx19) hsret_bnd (heq_send.trans hres_err) (by omega) (by omega) hsn.2.2.1 hdrop_exit)
      dsimp only [sp] at hm1288 ⊢; rw [hx23_sk, hm1288]; sep_perm
    · have hsk_m : (match Chain.sendKey (spqrHkdfWith F) ch1 (sOut.msg.epoch - 1#64) with
          | .ok (c1, out) => ch2 = c1 ∧ (Except.ok (idx, msgKey) : Except Error (BitVec 32 × List (BitVec 8))) = .ok out
          | .error (.err e) => ch2 = ch1 ∧ (Except.ok (idx, msgKey) : Except Error (BitVec 32 × List (BitVec 8))) = .error e
          | .error (.panic _) => False) := by rw [hsk_ok]; exact ⟨rfl, rfl⟩
      sym_call (liftSymOk chainSub0c80Atom 0x0c80 (chain_send_key_resolved_ok hsk_m
        (deps.chain_send_key_ok (sp + 0x590#64) (sp + 0x1260#64) ch1 ch2 (sOut.msg.epoch - 1#64) (.ok (idx, msgKey)) pa1 sa1)))
      have hcs_sk : Carbon.CalleeSavedPreserved _ _ := ‹_›
      have hsimd2 := simdCalleeSaved_step hsimd hcs_sk
      refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0d9c#64
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
        (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
      simp only [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right]
      refine Reaches.exists_left fun pa2 => ?_; refine Reaches.exists_left fun sa2 => ?_
      refine reaches_pull ⌜pa1 - B.chainSendKeyPhys ≤ pa2 ∧ sa1 - B.chainSendKeySlots ≤ sa2⌝
        (by sep_frame; exact Entails.rfl) ?_
      refine Reaches.pure_left fun ⟨hpa2, hsa2⟩ => ?_
      sym_bind_regs rSk
      have hcost_ok : sendAfterChain1Cost F B.chainSendKeyPhys optAllocPhysCost
            (B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed) sOut ch1 =
          B.chainSendKeyPhys + (optAllocPhysCost (112 * ch2.links.length) +
            (B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed)) ∧
          sendAfterChain1Cost F B.chainSendKeySlots optAllocSlotsCost
            (B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed) sOut ch1 =
          B.chainSendKeySlots + (optAllocSlotsCost (112 * ch2.links.length) +
            (B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed)) := by simp [sendAfterChain1Cost, hsk_ok]
      have hx23S : rSk.x23 = r1.x23 := rfl
      refine Reaches.mono_pre ?_
        (step_send_key_ok_0d9c_to_0fa4_ok (rSk := rSk) (ch2 := ch2) (idx := idx) (msgKey := msgKey) (pa2 := pa2) (sa2 := sa2)
          deps hpl hctx hrt_ctx hbok_out (by dsimp [rSk]) hsp0_al hsp0_bnd hsimd2
          (by dsimp [rSk]; exact hx19) (by dsimp [rSk]; exact hx26)
          (by dsimp [rSk]; exact hx28) (by dsimp [rSk]; exact hx29)
          (by dsimp [rSk]; exact hx21_or_x20) hsret_al hsret_bnd hcal_sn (by omega)
          hres_ok heq_send (hout_len _ hres_ok) (by omega) (by omega) (by omega) (by omega) hencode)
      dsimp only [sp]; rw [hx23S]; sep_perm

set_option maxHeartbeats 400000 in
private theorem step_0d60_to_0fa4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
    {B : CliSpqrSendBudgets} (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hdealloc : DeallocOk pl ctx m m.freeStackNeed)
    {sretPtr stateHdrPtr nextPtr : BitVec 64} {dqState dqTape : Dfrac} {stateBs tape esBs16 : List (BitVec 8)}
    {physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed calleeStack : Nat}
    {rb0 rb : MachineRegs} {stPb : PqRatchetState} {sOut : V1Send spqrPolyApi (spqrAuthApi F)} {ch0 : Chain}
    (hbok_out : BOkTight sOut.state)
    (hcal_sn : sendChainCalleeStack m B ≤ calleeStack)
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
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0d60#64)
      (ctx ∗ SendChainAt0d60 pl F K B m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape esBs16 physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed
        calleeStack rb0 rb stPb sOut ch0)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  dsimp only [SendChainAt0d60]; set sp := rb0.sp - 0x1f80#64
  have hcode := ctx_spqr_send_code hctx
  have hven100 := shiftAtomPl_no_veneers (parentId := spqrSendCoinsAtom.id)
    (subId := chainSub0c80Atom.id) (startOff := 0x0c80) hpl.no_veneers chainSub0c80Atom.id 0x100
  let plSub := shiftAtomPl pl spqrSendCoinsAtom.id chainSub0c80Atom.id 0x0c80
  have hsn := sendChainCalleeStack_bounds hcal_sn
  rw [Carbon.sepExists_sepConj_right]; refine Reaches.exists_left fun pa0 => ?_
  rw [Carbon.sepExists_sepConj_right]; refine Reaches.exists_left fun sa0 => ?_
  rw [← sepConj_assoc, sepConj_comm ctx, sepConj_assoc]
  refine Reaches.pure_left fun ⟨hsp_eq, hsp0_al, hsp0_bnd, hsimd, hx19, hx22, hx26, hx28, hx29,
    hpst, hx21_20, hes16, hsret_al, hsret_bnd, hch0, hmax, heq_send, hnp,
    hpa0_le, hsa0_le, hpa0_rem, hsa0_rem⟩ => ?_
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  rw [regsOwn_set_sp_pstate rb sp (Carbon.addPState rb.x21 1#64) hsp_eq hpst]
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  refine reaches_with_subAtom chainSub0c80Atom 0x0c80 0xe0 hcode chainSub0c80Atom_ok rfl fun _ => ?_
  sym_branch hbeq
  · refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0d84#64
      (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
      (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
    have hx21_eq : rb.x21 = vecNoneNicheWord := (add_one_eq_zero_iff_niche rb.x21).mp (by simpa using hbeq)
    sym_bind_regs rBr
    cases hkey : sOut.key with
    | some es =>
      refine reaches_pull (OptEsMovedRest m.Block rb.x21 rb.x27 esBs16 (some es)) (by sep_frame; exact Entails.rfl) ?_
      dsimp only [OptEsMovedRest]; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun cap => ?_
      rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hx21_cap, _, hlt, _⟩ => ?_
      exfalso; exact ofNat64_ne_niche hlt (hx21_cap.symm.trans hx21_eq)
    | none =>
      refine reaches_pull (OptEsMovedRest m.Block rb.x21 rb.x27 esBs16 none) (by sep_frame; exact Entails.rfl) ?_
      dsimp only [OptEsMovedRest]; refine Reaches.pure_left fun _ => ?_
      refine reaches_forget_ptsTo (sp + 0x1bc0#64) 16 (by sep_frame; exact Entails.rfl) hes16 ?_
      have hm5e8 : ptsToUninit (sp + 0x5e8#64) (0x1d70 - 0x5e8) =
          (ptsToUninit (sp + 0x5e8#64) (0x1bc0 - 0x5e8) ∗ ptsToUninit (sp + 0x1bc0#64) 16 ∗
           ptsToUninit (sp + 0x1bd0#64) (0x1d70 - 0x1bd0)) := by
        rw [show (0x1d70 - 0x5e8 : Nat) = (0x1bc0 - 0x5e8) + (16 + (0x1d70 - 0x1bd0)) from rfl]
        (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
      have hcost_n : sendAfterChain0Cost F B.chainAddEpochPhys B.chainSendKeyPhys optAllocPhysCost
            (B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed) sOut ch0 =
          sendAfterChain1Cost F B.chainSendKeyPhys optAllocPhysCost
            (B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed) sOut ch0 ∧
          sendAfterChain0Cost F B.chainAddEpochSlots B.chainSendKeySlots optAllocSlotsCost
            (B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed) sOut ch0 =
          sendAfterChain1Cost F B.chainSendKeySlots optAllocSlotsCost
            (B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed) sOut ch0 := by
        unfold sendAfterChain0Cost sendAfterChain1Cost
        simp only [hkey, Nat.zero_add]; exact ⟨rfl, rfl⟩
      refine Reaches.mono_pre ?_
        (step_0d84_to_0fa4_ok (r1 := rBr) (ch1 := ch0) (pa1 := pa0) (sa1 := sa0) deps hpl hctx hrt_ctx hdealloc
          hbok_out rfl hsp0_al hsp0_bnd
          (by dsimp [rBr]; exact hsimd) (by dsimp [rBr]; exact hx19) (by dsimp [rBr]; exact hx22)
          (by dsimp [rBr]; exact hx26) (by dsimp [rBr]; exact hx28) (by dsimp [rBr]; exact hx29)
          (Or.inl (by dsimp [rBr]; exact hx21_eq)) hsret_al hsret_bnd hcal_sn
          ⟨ch0, hch0, by rw [hkey]⟩ (by omega) heq_send hnp hout_len
          (by omega) (by omega) (by omega) (by omega) hdrop_exit hencode)
      have hx23_br : rBr.x23 = rb.x23 := rfl
      dsimp only [sp] at hm5e8 ⊢; rw [hx23_br, hm5e8]; sep_perm
  · have hx21_ne : rb.x21 ≠ vecNoneNicheWord := fun h =>
      Bool.eq_false_iff.mp hbeq ((add_one_eq_zero_iff_niche rb.x21).mpr h)
    cases hkey : sOut.key with
    | none =>
      refine reaches_sub_pull (CodeAtomLoaded chainSub0c80Atom plSub) ctx
        (OptEsMovedRest m.Block rb.x21 rb.x27 esBs16 none)
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
      dsimp only [OptEsMovedRest]; refine Reaches.pure_left fun h => False.elim (hx21_ne h)
    | some es =>
      obtain ⟨ch1, hadd, hch1_len⟩ := addEpoch_ok_of_chain0 (K := K) hch0 hkey hnp
      have hx20 : rb.x20 = 0#64 := hx21_20.resolve_left hx21_ne
      have hae_sn : B.chainAddEpochStack ≤ calleeStack := hsn.2.2.2.2.2.2.1
      have h590_al : (sp + 0x590#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
      have h590_bnd : (sp + 0x590#64).toNat + 0x58 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
      have h1260_al : (sp + 0x1260#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
      have h1260_bnd : (sp + 0x1260#64).toNat + 0x20 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
      have hcost_s : sendAfterChain0Cost F B.chainAddEpochPhys B.chainSendKeyPhys optAllocPhysCost
            (B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed) sOut ch0 =
          B.chainAddEpochPhys ch0.links.length + sendAfterChain1Cost F B.chainSendKeyPhys optAllocPhysCost
            (B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed) sOut ch1 ∧
          sendAfterChain0Cost F B.chainAddEpochSlots B.chainSendKeySlots optAllocSlotsCost
            (B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed) sOut ch0 =
          B.chainAddEpochSlots ch0.links.length + sendAfterChain1Cost F B.chainSendKeySlots optAllocSlotsCost
            (B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed) sOut ch1 := by
        unfold sendAfterChain0Cost sendAfterChain1Cost
        simp only [hkey, hadd, Except.toOption, Nat.add_assoc]; exact ⟨rfl, rfl⟩
      have hae_phys : B.chainAddEpochPhys ch0.links.length ≤ pa0 := by omega
      have hae_slots : B.chainAddEpochSlots ch0.links.length ≤ sa0 := by omega
      have h5e8_split : ptsToUninit (sp + 0x5e8#64) (0x1bc0 - 0x5e8) =
          (ptsToUninit (sp + 0x5e8#64) (0x1260 - 0x5e8) ∗ ptsToUninit (sp + 0x1260#64) 8 ∗
           ptsToUninit (sp + 0x1268#64) 8 ∗ ptsToUninit (sp + 0x1270#64) 16 ∗
           ptsToUninit (sp + 0x1280#64) (0x1bc0 - 0x1280)) := by
        rw [show (0x1bc0 - 0x5e8 : Nat) = (0x1260 - 0x5e8) + (8 + (8 + (16 + (0x1bc0 - 0x1280)))) from rfl]
        (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
      rw [h5e8_split]
      refine reaches_to_subCtx (CodeAtomLoaded chainSub0c80Atom plSub) ctx
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x100
      have hpackEs :
          (ptsTo (sp + 0x1260#64) .full (leBytes64 rb.x21) ∗ ptsTo (sp + 0x1268#64) .full (leBytes64 rb.x27) ∗
           ptsTo (sp + 0x1270#64) .full esBs16 ∗
           OptEsMovedRest m.Block rb.x21 rb.x27 esBs16 (some es)) ⊢
          EpochSecretOwn m.Block (sp + 0x1260#64) .full es := by
        have h := optEsMoved_to_epochSecretOwn m.Block (sp + 0x1260#64) rb.x21 rb.x27 esBs16 es h1260_bnd
        dsimp only [ptsToU64] at h; simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
      refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0d80#64
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
        (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
      simp only [leBytes128_word128_exact hes16]
      refine reaches_entails_at _ _ (by sep_frame; exact Entails.rfl) hpackEs ?_
      refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
      refine reaches_with_subAtom chainSub0c80Atom 0x0c80 0x100 hcode chainSub0c80Atom_ok rfl fun _ => ?_
      sym_call (liftSymOk chainSub0c80Atom 0x0c80 (deps.chain_add_epoch_ok (sp + 0x590#64) (sp + 0x1260#64) ch0 ch1 es pa0 sa0))
      have hcs_ae : Carbon.CalleeSavedPreserved _ _ := ‹_›
      have hsimd2 := simdCalleeSaved_step hsimd hcs_ae
      refine reaches_exit_sub chainSub0c80Atom 0x0c80 ctx 0x0d84#64
        (by generalize CodeAtomLoaded chainSub0c80Atom _ = c1; generalize ctx = c2; sep_frame; exact Entails.rfl)
        (by simp only [shiftAtomPl_atomAddr_self, BitVec.add_assoc, BitVec.reduceAdd]) ?_
      simp only [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right]
      refine Reaches.exists_left fun pa1 => ?_; refine Reaches.exists_left fun sa1 => ?_
      refine reaches_pull ⌜pa0 - B.chainAddEpochPhys ch0.links.length ≤ pa1 ∧ sa0 - B.chainAddEpochSlots ch0.links.length ≤ sa1⌝
        (by sep_frame; exact Entails.rfl) ?_
      refine Reaches.pure_left fun ⟨hpa1, hsa1⟩ => ?_
      sym_bind_regs rAe
      refine reaches_forget_ptsTo (sp + 0x1bc0#64) 16 (by sep_frame; exact Entails.rfl) hes16 ?_
      have hm5e8 : ptsToUninit (sp + 0x5e8#64) (0x1d70 - 0x5e8) =
          (ptsToUninit (sp + 0x5e8#64) (0x1260 - 0x5e8) ∗ ptsToUninit (sp + 0x1260#64) 0x20 ∗
           ptsToUninit (sp + 0x1280#64) (0x1bc0 - 0x1280) ∗ ptsToUninit (sp + 0x1bc0#64) 16 ∗
           ptsToUninit (sp + 0x1bd0#64) (0x1d70 - 0x1bd0)) := by
        rw [show (0x1d70 - 0x5e8 : Nat) = (0x1260 - 0x5e8) + (0x20 + ((0x1bc0 - 0x1280) + (16 + (0x1d70 - 0x1bd0)))) from rfl]
        (repeat rw [Carbon.ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
      have hx23_ae : rAe.x23 = rb.x23 := rfl
      refine Reaches.mono_pre ?_
        (step_0d84_to_0fa4_ok (r1 := rAe) (ch1 := ch1) (pa1 := pa1) (sa1 := sa1) deps hpl hctx hrt_ctx hdealloc hbok_out (by dsimp [rAe]) hsp0_al hsp0_bnd hsimd2
          (by dsimp [rAe]; exact hx19) (by dsimp [rAe]; exact hx22) (by dsimp [rAe]; exact hx26)
          (by dsimp [rAe]; exact hx28) (by dsimp [rAe]; exact hx29)
          (Or.inr (by dsimp [rAe]; exact hx20)) hsret_al hsret_bnd hcal_sn
          ⟨ch0, hch0, by rw [hkey]; exact hadd⟩ (by rw [hch1_len]; exact hmax) heq_send hnp hout_len
          (by omega) (by omega) (by omega) (by omega) hdrop_exit hencode)
      dsimp only [sp] at hm5e8 ⊢; rw [hx23_ae, hm5e8]; sep_perm

/-! ## 2. Top-Level `SendChainAt0c00` Cut-Point Closure (`send_chain_0c00_ok`) -/

/-- Full `0x0c00..0x1004` chain-step closure (`0-sorry`). -/
theorem send_chain_0c00_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    (hencode : ∀ (rbE : MachineRegs) (newPb : PqRatchetState) (v1Pb' : V1State) (out : Send) (mk : List (BitVec 8)),
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1004#64)
        (ctx ∗ SendEncodeAt1004 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed
          calleeStack rb0 rbE newPb v1Pb' out mk)
        (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0c00#64)
      (ctx ∗ SendChainAt0c00 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed
        (sendChainPhysNeed F B encodePhysNeed stPb sOut)
        (sendChainSlotsNeed F B encodeSlotsNeed stPb sOut) calleeStack rb0 rb stPb sOut)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  have hdrop_exit := fun rbExit => send_drop_exit_11fc_ok (onExit := onExit) F K m.Heap m.Block
    sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape physAvail slotsAvail physNeed slotsNeed
    calleeStack rb0 rbExit (ctx_spqr_send_code hctx)
  exact step_0c00_to_0d60_ok deps hpl hctx hrt_ctx hm_ctx hbok_out hcal_sn hch_max hout_len hdrop_exit hencode
    fun _ _ _ => step_0d60_to_0fa4_ok deps hpl hctx hrt_ctx (dealloc_ctx_ok deps hrt_ctx hm_ctx)
      hbok_out hcal_sn hout_len hdrop_exit hencode

end LibsignalBinary.Proofs.Cli.SpqrSendChain
