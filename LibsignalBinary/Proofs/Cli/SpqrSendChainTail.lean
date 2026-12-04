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
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainCleanup -- proof-setup: allow-public-import

/-!
# Message Serialization, `States::into_pb`, & `vn ≤ 0` Tail (`0x0f80..0x1004`) (`Cli.SpqrSendChainTail`)

Proves `0-sorry` the shared serialization tail `0x0fa4..0x1004` (`Message::serialize`, non-empty &
`Version::v1` header checks, `States` `memcpy`, `States::into_pb` -> `SendEncodeAt1004`) and the
`vn.minVersion ≤s 0` chainless path `0x0f80..0x0fa4` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendChainTail

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs Reaches
  StackBelow regsOwn ptsTo ptsToU8 ptsToU64 ptsToUninit ptsToUninit_add
  ptsTo_append pure_sepConj_intro_left sepConj_assoc sepConj_mono_right
  sepExists_intro sepExists_sepConj_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Version ChainPB VersionNegotiationPB PqRatchetState V1State V1Send Send
  spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith pqRatchetStateToPb sendAfterStates send
)
open CryptoVerification.SpqrV1Sync.SendTotal (BOkTight)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  spqrSendCoinsAtom CliSpqrSendPlacement CliSpqrSendLoadedCtx
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn MessageOwn OptVersionNegotiationPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (V1StatePBOwn StatesOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (
  coinsTapePad spqrSendTapeAfter
  messageSerializeCallSpec_frameX16 messageSerializeCallSpec_frameX30
  statesIntoPbSpec_frameX16 statesIntoPbSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  spqrSendNextPtrAfter CliSpqrSendBudgets CliSpqrSendExtDeps
)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (message_serialize_cons_one)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (relocatable_statesOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  cap_ofNat64_eq_zero_iff
  reaches_open_byteVec reaches_forget_ptsTo reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (
  SimdCalleeSaved SavedCalleeRegsOwn
  SendExitPost ChainSlotAt0x60 SplitOptChainPBOwn SplitMsgKeyVecOwn SendEncodeAt1004
)
open LibsignalBinary.Proofs.Cli.SpqrSendChainPure (sendAfterStates_vn_le_zero)
open LibsignalBinary.Proofs.Cli.SpqrSendChainLayout (
  ctx_spqr_send_code memcpy_uninit_ctx_ok OptEsMovedRest
  splitOptChainPB_none_of_72 splitMsgKeyVecOwn_empty reaches_forget_messageOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendChainCleanup (
  reaches_pull reaches_to_ctx_regs reaches_entails_at simdCalleeSaved_step
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  messageSerializeCallSpec_frameX16 messageSerializeCallSpec_frameX30
  statesIntoPbSpec_frameX16 statesIntoPbSpec_frameX30

private theorem reaches_split_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr (m + n) ∗ R)
    (hk : Reaches onExit pc ((ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (by rw [ptsToUninit_add h]; exact Entails.rfl)) hk

attribute [local irreducible] CliSpqrSendLoadedCtx
set_option maxRecDepth 100000

private theorem regsOwn_set_sp (r : MachineRegs) (sp : BitVec 64) (hsp : r.sp = sp) :
    regsOwn r = regsOwn { r with sp := sp } := by
  congr 1; cases r; dsimp only at hsp ⊢; subst hsp; rfl

private theorem regsOwn_set_sp_x26 (r : MachineRegs) (sp v26 : BitVec 64)
    (hsp : r.sp = sp) (hx26 : r.x26 = v26) :
    regsOwn r = regsOwn { r with sp := sp, x26 := v26 } := by
  congr 1; cases r; dsimp only at hsp hx26 ⊢; subst hsp hx26; rfl

/-! ## 1. Shared Tail `0x0fa4..0x1004` (`Message::serialize`, `memcpy`, `States::into_pb`) -/

set_option maxHeartbeats 400000 in
/-- Second half `0x0fd8..0x1004` (`States` `memcpy` + `States::into_pb` -> `SendEncodeAt1004`). -/
private theorem send_serialize_0fd8_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape msgKey : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed calleeStack pa1 sa1 : Nat)
    (rb0 rMid : MachineRegs) (stPb : PqRatchetState) (optChainPb : Option ChainPB)
    (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (idx : BitVec 32)
    (hbok_out : BOkTight sOut.state)
    (hsp_eq : rMid.sp = rb0.sp - 0x1f80#64)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsimd : SimdCalleeSaved rb0 rMid)
    (hx19 : rMid.x19 = sretPtr)
    (hx26 : rMid.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx28 : rMid.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64)
    (hx29 : rMid.x29 = rb0.sp - 0x60#64)
    (hx21_or_x20 : rMid.x21 = vecNoneNicheWord ∨ rMid.x20 = 0#64)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (hipb_sn : B.statesIntoPbStack ≤ calleeStack)
    (hpa1_need : B.statesIntoPbPhys + encodePhysNeed ≤ pa1)
    (hsa1_need : B.statesIntoPbSlots + encodeSlotsNeed ≤ sa1)
    (hpa1_rem : physAvail - physNeed ≤ pa1 - (B.statesIntoPbPhys + encodePhysNeed))
    (hsa1_rem : slotsAvail - slotsNeed ≤ sa1 - (B.statesIntoPbSlots + encodeSlotsNeed))
    (hser_ne : sOut.msg.serialize idx ≠ [])
    (hres_eq : (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 =
      .ok { state := CryptoVerification.LibsignalSpqrV1.Proto.encodeState
              { inner := some (.v1 sOut.state.into_pb)
                versionNegotiation := stPb.versionNegotiation
                chain := optChainPb }
            msg := sOut.msg.serialize idx
            key := if msgKey.isEmpty then none else some msgKey })
    (hout_len : (CryptoVerification.LibsignalSpqrV1.Proto.encodeState
      { inner := some (.v1 sOut.state.into_pb)
        versionNegotiation := stPb.versionNegotiation
        chain := optChainPb }).length < 2 ^ 31)
    (hencode : ∀ (rbE : MachineRegs) (newPb : PqRatchetState) (v1Pb' : V1State)
      (out : Send) (mk : List (BitVec 8)),
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1004#64)
        (ctx ∗ SendEncodeAt1004 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed
          calleeStack rb0 rbE newPb v1Pb' out mk)
        (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0fd8#64)
      (ctx ∗ regsOwn rMid ∗ StackBelow sp calleeStack ∗
        ptsToUninit sp 0x08 ∗
        SplitMsgKeyVecOwn m.Block (sp + 0x08#64) (sp + 0x28#64) rMid.x22 msgKey ∗
        ptsToUninit (sp + 0x10#64) 0x18 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        ChainSlotAt0x60 m.Block sp rMid.x23 ∗
        ptsToUninit (sp + 0xb0#64) 0xe0 ∗
        StatesOwn m.Block (sp + 0x190#64) .full sOut.state ∗
        ptsToUninit (sp + 0x530#64) (0xd90 - 0x530) ∗
        SplitOptChainPBOwn m.Block rMid.x25 (sp + 0xd90#64) optChainPb ∗
        ptsToUninit (sp + 0xdd8#64) (0xff0 - 0xdd8) ∗
        SpqrByteVecOwn m.Block (sp + 0xff0#64) .full (sOut.msg.serialize idx) ∗
        ptsToUninit (sp + 0x1008#64) (0x1260 - 0x1008) ∗
        ptsToUninit (sp + 0x1260#64) (0x1d70 - 0x1260) ∗
        MessageOwn (sp + 0x1d70#64) .full sOut.msg ∗
        ptsToUninit (sp + 0x1da0#64) (0x1f20 - 0x1da0) ∗
        SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
        ptsToUninit sretPtr 0x48 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
          (spqrSendTapeAfter F K stateBs tape) ∗
        m.Heap pa1 sa1)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  dsimp only
  set sp := rb0.sp - 0x1f80#64
  have hcode := ctx_spqr_send_code hctx
  have hven0ff0 := hpl.no_veneers spqrSendCoinsAtom.id 0x0ff0
  have hven1000 := hpl.no_veneers spqrSendCoinsAtom.id 0x1000
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  rw [regsOwn_set_sp rMid sp hsp_eq]
  refine reaches_split_uninit (sp + 0x1260#64) 0x3a0 (0x1d70 - 0x1600) (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show (sp + 0x1260#64) + 0x3a0#64 = sp + 0x1600#64 by bv_omega]
  refine reaches_entails_at (StatesOwn m.Block (sp + 0x190#64) .full sOut.state) _
    (by sep_frame; exact Entails.rfl)
    (relocatable_statesOwn m.Block sOut.state (sp + 0x190#64) (by dsimp [sp]; bv_omega)) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun stBs => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun Hst => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨hst_len, hst_pack⟩ => ?_
  have h190_mc : (sp + 0x190#64).toNat + (BitVec.ofNat 64 stBs.length).toNat ≤ 2 ^ 64 := by
    rw [hst_len]; dsimp [sp]; bv_omega
  have h1260_mc : (sp + 0x1260#64).toNat + (BitVec.ofNat 64 stBs.length).toNat ≤ 2 ^ 64 := by
    rw [hst_len]; dsimp [sp]; bv_omega
  have h1260_928 : (sp + 0x1260#64).toNat + 928 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h190_928 : (sp + 0x190#64).toNat + 928 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x0ff0
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 928#64) = BitVec.ofNat 64 stBs.length by rw [hst_len]; rfl]
  sym_call (memcpy_uninit_ctx_ok hpl hrt_ctx .full stBs)
  have hsimd2 := simdCalleeSaved_step hsimd hcs; clear hcs
  sym_bind_regs r2
  rw [regsOwn_set_sp r2 sp (by simp [r2])]
  refine reaches_forget_ptsTo (sp + 0x190#64) 0x3a0
    (by sep_frame; exact Entails.rfl) hst_len ?_
  refine reaches_entails_at (ptsTo (sp + 0x1260#64) .full stBs ∗ Hst)
    (StatesOwn m.Block (sp + 0x1260#64) .full sOut.state)
    (by sep_frame; exact Entails.rfl) (hst_pack (sp + 0x1260#64) (by dsimp [sp]; bv_omega)) ?_
  refine reaches_split_uninit (sp + 0x530#64) 0x60 (0xd90 - 0x590) (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show (sp + 0x530#64) + 0x60#64 = sp + 0x590#64 by bv_omega]
  refine reaches_split_uninit (sp + 0x590#64) 0xe0 (0xd90 - 0x670) (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show (sp + 0x590#64) + 0xe0#64 = sp + 0x670#64 by bv_omega]
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  have h1260_al : (sp + 0x1260#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
  have h1260_bnd : (sp + 0x1260#64).toNat + 0x3a0 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h590_al : (sp + 0x590#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
  have h590_bnd : (sp + 0x590#64).toNat + 0xe0 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  sym_steps to 0x1000
  sym_call (deps.states_into_pb_ok (sp + 0x1260#64) (sp + 0x590#64) sOut.state pa1 sa1 hbok_out)
  have hsimd3 := simdCalleeSaved_step hsimd2 ‹Carbon.CalleeSavedPreserved _ _›
  rw [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right, Carbon.sepExists_sepConj_right,
    Carbon.sepExists_sepConj_right]
  refine Reaches.exists_left fun pa2 => ?_
  rw [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right, Carbon.sepExists_sepConj_right,
    Carbon.sepExists_sepConj_right]
  refine Reaches.exists_left fun sa2 => ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜pa1 - B.statesIntoPbPhys ≤ pa2 ∧ sa1 - B.statesIntoPbSlots ≤ sa2⌝ ∗ _) ?_
  refine Reaches.pure_left fun ⟨hpa2, hsa2⟩ => ?_
  refine reaches_forget_messageOwn (sp + 0x1d70#64) sOut.msg
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0xb0#64) 0xe0 0x3a0 (by decide)
    (by rw [show (sp + 0xb0#64) + 0xe0#64 = sp + 0x190#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0xb0#64) 0x480 0x60 (by decide)
    (by rw [show 0xe0 + 0x3a0 = 0x480 from rfl,
            show (sp + 0xb0#64) + 0x480#64 = sp + 0x530#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x1008#64) (0x1260 - 0x1008) 0x3a0 (by decide)
    (by rw [show (sp + 0x1008#64) + BitVec.ofNat 64 (0x1260 - 0x1008) = sp + 0x1260#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x1008#64) (0x1600 - 0x1008) (0x1d70 - 0x1600) (by decide)
    (by rw [show (0x1260 - 0x1008) + 0x3a0 = 0x1600 - 0x1008 from rfl,
            show (sp + 0x1008#64) + BitVec.ofNat 64 (0x1600 - 0x1008) = sp + 0x1600#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x1008#64) (0x1d70 - 0x1008) 0x30 (by decide)
    (by rw [show (0x1600 - 0x1008) + (0x1d70 - 0x1600) = 0x1d70 - 0x1008 from rfl,
            show (sp + 0x1008#64) + BitVec.ofNat 64 (0x1d70 - 0x1008) = sp + 0x1d70#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (sp + 0x1008#64) (0x1da0 - 0x1008) (0x1f20 - 0x1da0) (by decide)
    (by rw [show (0x1d70 - 0x1008) + 0x30 = 0x1da0 - 0x1008 from rfl,
            show (sp + 0x1008#64) + BitVec.ofNat 64 (0x1da0 - 0x1008) = sp + 0x1da0#64 by bv_omega]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rbE
  let newPb : PqRatchetState :=
    { inner := some (.v1 sOut.state.into_pb)
      versionNegotiation := stPb.versionNegotiation
      chain := optChainPb }
  let out : Send :=
    { state := CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb
      msg := sOut.msg.serialize idx
      key := if msgKey.isEmpty then none else some msgKey }
  have hspE : rbE.sp = sp := by dsimp [rbE]
  have hx19E : rbE.x19 = sretPtr := by dsimp [rbE, r2]; exact hx19
  have hx20E : rbE.x20 = rMid.x20 := by dsimp [rbE, r2]
  have hx21E : rbE.x21 = rMid.x21 := by dsimp [rbE, r2]
  have hx22E : rbE.x22 = rMid.x22 := by dsimp [rbE, r2]
  have hx23E : rbE.x23 = rMid.x23 := by dsimp [rbE, r2]
  have hx24E : rbE.x24 = sp + 0x1260#64 := by dsimp [rbE, r2]
  have hx25E : rbE.x25 = rMid.x25 := by dsimp [rbE, r2]
  have hx26E : rbE.x26 = sp + 0x1260#64 := by dsimp [rbE, r2]; exact hx26
  have hx28E : rbE.x28 = sp + 0x1060#64 := by dsimp [rbE, r2]; exact hx28
  have hx29E : rbE.x29 = rb0.sp - 0x60#64 := by dsimp [rbE, r2]; exact hx29
  have hsimdE : SimdCalleeSaved rb0 rbE := by dsimp [rbE]; exact hsimd3
  rw [← hx22E, ← hx23E, ← hx25E]
  refine Reaches.mono_pre ?_ (hencode rbE newPb sOut.state.into_pb out msgKey)
  unfold SendEncodeAt1004
  dsimp only
  rw [show 0x480 + 0x60 = 0x590 - 0xb0 from rfl,
      show (0x1da0 - 0x1008) + (0x1f20 - 0x1da0) = 0x1f20 - 0x1008 from rfl]
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ pa2)
  refine Entails.trans ?_ (sepExists_intro _ sa2)
  refine pure_sepConj_intro_left
    ⟨hspE, hsp0_al, hsp0_bnd, hsimdE, hx19E, hx24E, hx26E, hx28E, hx29E,
     hsret_al, hsret_bnd, by rw [hx21E, hx20E]; exact hx21_or_x20,
     rfl, rfl, hout_len, hser_ne, rfl, hres_eq,
     by omega, by omega, by omega, by omega⟩ ?_
  sep_perm

set_option maxHeartbeats 400000 in
/-- Executes `0x0fa4..0x1004` (`Message::serialize`, non-empty & `Version::v1` guards, `States`
`memcpy`, `States::into_pb`), folds `SendEncodeAt1004`, and closes into `hencode`. -/
theorem send_serialize_0fa4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape msgKey : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed calleeStack pa sa : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (optChainPb : Option ChainPB)
    (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (idx : BitVec 32)
    (hbok_out : BOkTight sOut.state)
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsimd : SimdCalleeSaved rb0 rb)
    (hx19 : rb.x19 = sretPtr)
    (hx24 : rb.x24.truncate 32 = idx)
    (hx26 : rb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx28 : rb.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64)
    (hx29 : rb.x29 = rb0.sp - 0x60#64)
    (hx21_or_x20 : rb.x21 = vecNoneNicheWord ∨ rb.x20 = 0#64)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (hser_sn : B.msgSerializeStack ≤ calleeStack)
    (hipb_sn : B.statesIntoPbStack ≤ calleeStack)
    (hpa_need : B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed ≤ pa)
    (hsa_need : B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed ≤ sa)
    (hpa_rem : physAvail - physNeed ≤ pa - (B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed))
    (hsa_rem : slotsAvail - slotsNeed ≤ sa - (B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed))
    (hres_eq : (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 =
      .ok { state := CryptoVerification.LibsignalSpqrV1.Proto.encodeState
              { inner := some (.v1 sOut.state.into_pb)
                versionNegotiation := stPb.versionNegotiation
                chain := optChainPb }
            msg := sOut.msg.serialize idx
            key := if msgKey.isEmpty then none else some msgKey })
    (hout_len : (CryptoVerification.LibsignalSpqrV1.Proto.encodeState
      { inner := some (.v1 sOut.state.into_pb)
        versionNegotiation := stPb.versionNegotiation
        chain := optChainPb }).length < 2 ^ 31)
    (hencode : ∀ (rbE : MachineRegs) (newPb : PqRatchetState) (v1Pb' : V1State)
      (out : Send) (mk : List (BitVec 8)),
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1004#64)
        (ctx ∗ SendEncodeAt1004 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed
          calleeStack rb0 rbE newPb v1Pb' out mk)
        (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0fa4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
        ptsToUninit sp 0x08 ∗
        SplitMsgKeyVecOwn m.Block (sp + 0x08#64) (sp + 0x28#64) rb.x22 msgKey ∗
        ptsToUninit (sp + 0x10#64) 0x18 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        ChainSlotAt0x60 m.Block sp rb.x23 ∗
        ptsToUninit (sp + 0xb0#64) 0xe0 ∗
        StatesOwn m.Block (sp + 0x190#64) .full sOut.state ∗
        ptsToUninit (sp + 0x530#64) (0xd90 - 0x530) ∗
        SplitOptChainPBOwn m.Block rb.x25 (sp + 0xd90#64) optChainPb ∗
        ptsToUninit (sp + 0xdd8#64) (0x1d70 - 0xdd8) ∗
        MessageOwn (sp + 0x1d70#64) .full sOut.msg ∗
        ptsToUninit (sp + 0x1da0#64) (0x1f20 - 0x1da0) ∗
        SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
        ptsToUninit sretPtr 0x48 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
          (spqrSendTapeAfter F K stateBs tape) ∗
        m.Heap pa sa)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  dsimp only
  set sp := rb0.sp - 0x1f80#64
  have hcode := ctx_spqr_send_code hctx
  have hven0fb4 := hpl.no_veneers spqrSendCoinsAtom.id 0x0fb4
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have h1d70_al : (sp + 0x1d70#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
  have h1d70_bnd : (sp + 0x1d70#64).toNat + 0x28 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h0ff0_al : (sp + 0xff0#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
  have h0ff0_bnd : (sp + 0xff0#64).toNat + 24 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have hrb : regsOwn rb = regsOwn { rb with sp := sp, x26 := sp + 0x1260#64 } := by
    congr 1; cases rb; dsimp only at hsp_eq hx26 ⊢; subst hsp_eq hx26; rfl
  rw [hrb]
  refine reaches_split_uninit (sp + 0xdd8#64) (0xff0 - 0xdd8) (0x1d70 - 0xff0) (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show (sp + 0xdd8#64) + BitVec.ofNat 64 (0xff0 - 0xdd8) = sp + 0xff0#64 by bv_omega]
  refine reaches_split_uninit (sp + 0xff0#64) 24 (0x1d70 - 0x1008) (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show (sp + 0xff0#64) + 24#64 = sp + 0x1008#64 by bv_omega]
  refine reaches_split_uninit (sp + 0x1008#64) (0x1260 - 0x1008) (0x1d70 - 0x1260) (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show (sp + 0x1008#64) + BitVec.ofNat 64 (0x1260 - 0x1008) = sp + 0x1260#64 by bv_omega]
  refine reaches_split_uninit (sp + 0x1260#64) 1 (0x1d70 - 0x1261) (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show (sp + 0x1260#64) + 1#64 = sp + 0x1261#64 by bv_omega]
  refine reaches_pull (ptsToUninit (sp + 0x1260#64) 1) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.materialize_uninit (sp + 0x1260#64) 1 fun b26 hb26 => ?_
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x0fb4
  sym_call (deps.message_serialize_ok (sp + 0x1d70#64) (sp + 0xff0#64) .full sOut.msg idx pa sa)
  have hcs1 : Carbon.CalleeSavedPreserved _ _ := ‹_›
  rw [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right, Carbon.sepExists_sepConj_right,
    Carbon.sepExists_sepConj_right]
  refine Reaches.exists_left fun pa1 => ?_
  rw [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right, Carbon.sepExists_sepConj_right,
    Carbon.sepExists_sepConj_right]
  refine Reaches.exists_left fun sa1 => ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜pa - B.msgSerializePhys ≤ pa1 ∧ sa - B.msgSerializeSlots ≤ sa1⌝ ∗ _) ?_
  refine Reaches.pure_left fun ⟨hpa1, hsa1⟩ => ?_
  sym_bind_regs r1
  rw [regsOwn_set_sp_x26 r1 sp (sp + 0x1260#64) (by simp [r1]) (by simp [r1])]
  obtain ⟨tl, hcons⟩ := message_serialize_cons_one sOut.msg idx
  refine reaches_open_byteVec (sp + 0xff0#64) (sOut.msg.serialize idx)
    (by sep_frame; exact Entails.rfl) ?_
  intro msgCap msgBufPtr hmsgLe hmsgLt63 hmsgNe hmsgBnd
  have hser_len_pos : 1 ≤ (sOut.msg.serialize idx).length := by rw [hcons]; simp
  have hmsgCap_ne : msgCap ≠ 0 := by omega
  simp only [hmsgCap_ne, ↓reduceIte,
    show (sp + 0xff0#64) + 8#64 = sp + 0xff8#64 by bv_omega,
    show (sp + 0xff0#64) + 16#64 = sp + 0x1000#64 by bv_omega]
  have hbuf_split : ptsTo msgBufPtr .full (sOut.msg.serialize idx) =
      (ptsToU8 msgBufPtr .full 1#8 ∗ ptsTo (msgBufPtr + 1#64) .full tl) := by
    rw [hcons]
    have ha := ptsTo_append (addr := msgBufPtr) (dq := .full)
      (bs1 := [1#8]) (bs2 := tl) (by have := hmsgLe; rw [hcons] at this; simp at this ⊢; omega)
    change ptsTo msgBufPtr .full (1#8 :: tl) = (ptsTo msgBufPtr .full [1#8] ∗ ptsTo (msgBufPtr + 1#64) .full tl)
    simpa using ha
  rw [hbuf_split]
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x0fbc
  sym_branch hcbz
  · exfalso
    have h0 := (cap_ofNat64_eq_zero_iff (by omega : (sOut.msg.serialize idx).length < 2 ^ 63)).mp
      (by simpa using hcbz)
    omega
  · sym_steps to 0x0fd4
    sym_branch hbne
    have hmsg_repack :
        (ptsToU64 (sp + 0xff0#64) .full (BitVec.ofNat 64 msgCap) ∗
         ptsToU64 (sp + 0xff8#64) .full msgBufPtr ∗
         ptsToU64 (sp + 0x1000#64) .full (BitVec.ofNat 64 (sOut.msg.serialize idx).length) ∗
         (ptsToU8 msgBufPtr .full 1#8 ∗ ptsTo (msgBufPtr + 1#64) .full tl) ∗
         ptsToUninit (msgBufPtr + BitVec.ofNat 64 (sOut.msg.serialize idx).length)
           (msgCap - (sOut.msg.serialize idx).length) ∗
         m.Block msgBufPtr msgCap) ⊢
        SpqrByteVecOwn m.Block (sp + 0xff0#64) .full (sOut.msg.serialize idx) := by
      rw [← hbuf_split]
      unfold SpqrByteVecOwn RustVecU8Own
      simp only [↓reduceIte,
        show (sp + 0xff0#64) + 8#64 = sp + 0xff8#64 by bv_omega,
        show (sp + 0xff0#64) + 16#64 = sp + 0x1000#64 by bv_omega]
      refine Entails.trans ?_ (sepExists_intro _ msgCap)
      refine Entails.trans ?_ (sepExists_intro _ msgBufPtr)
      exact pure_sepConj_intro_left ⟨by dsimp [sp]; bv_omega, hmsgLe, hmsgLt63, hmsgNe, hmsgBnd⟩
        (by simp only [hmsgCap_ne, ↓reduceIte]; sep_perm)
    refine reaches_entails_at _ _ (by sep_frame; exact Entails.rfl) hmsg_repack ?_
    refine reaches_forget_ptsTo (sp + 0x1260#64) 1 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_merge_uninit (sp + 0x1260#64) 1 (0x1d70 - 0x1261) (by decide)
      (by rw [show (sp + 0x1260#64) + 1#64 = sp + 0x1261#64 by bv_omega]
          sep_frame; exact Entails.rfl) ?_
    rw [show 1 + (0x1d70 - 0x1261) = 0x1d70 - 0x1260 from rfl]
    refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rMid
    have hx19M : rMid.x19 = sretPtr := by dsimp [rMid, r1]; exact hx19
    have hx20M : rMid.x20 = rb.x20 := by dsimp [rMid, r1]
    have hx21M : rMid.x21 = rb.x21 := by dsimp [rMid, r1]
    have hx22M : rMid.x22 = rb.x22 := by dsimp [rMid, r1]
    have hx23M : rMid.x23 = rb.x23 := by dsimp [rMid, r1]
    have hx25M : rMid.x25 = rb.x25 := by dsimp [rMid, r1]
    have hx26M : rMid.x26 = sp + 0x1260#64 := by dsimp [rMid, r1]
    have hx28M : rMid.x28 = sp + 0x1060#64 := by dsimp [rMid, r1]; exact hx28
    have hx29M : rMid.x29 = rb0.sp - 0x60#64 := by dsimp [rMid, r1]; exact hx29
    have hsimdM : SimdCalleeSaved rb0 rMid := by
      have s1 := simdCalleeSaved_step hsimd hcs1
      dsimp [rMid]; exact s1
    rw [← hx22M, ← hx23M, ← hx25M]
    refine Reaches.mono_pre ?_
      (send_serialize_0fd8_ok deps hpl hctx hrt_ctx sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape msgKey physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed
        calleeStack pa1 sa1 rb0 rMid stPb optChainPb sOut idx hbok_out
        (by dsimp [rMid]) hsp0_al hsp0_bnd hsimdM hx19M hx26M hx28M hx29M
        (by rw [hx21M, hx20M]; exact hx21_or_x20) hsret_al hsret_bnd hipb_sn
        (by omega) (by omega) (by omega) (by omega) (by rw [hcons]; simp) hres_eq hout_len hencode)
    dsimp only [sp]; sep_perm

/-! ## 2. `vn.minVersion ≤s 0` Chainless Path (`0x0f80..0x0fa4` -> `send_serialize_0fa4_ok`) -/

/-- Executes `0x0f80..0x0fa4` when `stPb.chain = none`, `stPb.versionNegotiation = some vn`, and
`vn.minVersion ≤s 0`: proves `sOut.key = none` (`x21 = -1#64`), initializes empty `msgKey = []` and
`optChainPb = none`, and closes into `send_serialize_0fa4_ok`. -/
theorem send_vn_le_zero_0f80_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets}
    (deps : CliSpqrSendExtDeps onExit pl ctx m F K B)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape esBs16 : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed calleeStack pa sa : Nat)
    (rb0 rb : MachineRegs) (stPb : PqRatchetState) (vn : VersionNegotiationPB)
    (sOut : V1Send spqrPolyApi (spqrAuthApi F))
    (hbok_out : BOkTight sOut.state)
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hsimd : SimdCalleeSaved rb0 rb)
    (hx19 : rb.x19 = sretPtr)
    (hx26 : rb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx28 : rb.x28 = (rb0.sp - 0x1f80#64) + 0x1060#64)
    (hx29 : rb.x29 = rb0.sp - 0x60#64)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (hser_sn : B.msgSerializeStack ≤ calleeStack)
    (hipb_sn : B.statesIntoPbStack ≤ calleeStack)
    (hch_none : stPb.chain = none)
    (hvn_some : stPb.versionNegotiation = some vn)
    (hle0 : Version.v0.toI32.slt vn.minVersion = false)
    (heq_send : (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 =
      sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
        sOut.msg sOut.key sOut.state)
    (hnp : ∀ p, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state ≠ .error (.panic p))
    (hout_len : ∀ out, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb)
      sOut.msg sOut.key sOut.state = .ok out → out.state.length < 2 ^ 31)
    (hpa_need : B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed ≤ pa)
    (hsa_need : B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed ≤ sa)
    (hpa_rem : physAvail - physNeed ≤ pa - (B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed))
    (hsa_rem : slotsAvail - slotsNeed ≤ sa - (B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed))
    (hencode : ∀ (rbE : MachineRegs) (newPb : PqRatchetState) (v1Pb' : V1State)
      (out : Send) (mk : List (BitVec 8)),
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1004#64)
        (ctx ∗ SendEncodeAt1004 pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed
          calleeStack rb0 rbE newPb v1Pb' out mk)
        (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
          stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0)) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0f80#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp calleeStack ∗
        OptEsMovedRest m.Block rb.x21 rb.x27 esBs16 sOut.key ∗
        ptsToUninit sp 0x30 ∗
        OptVersionNegotiationPBOwn m.Block (sp + 0x30#64) .full stPb.versionNegotiation ∗
        ChainSlotAt0x60 m.Block sp rb.x23 ∗
        ptsToUninit (sp + 0xb0#64) 0xe0 ∗
        StatesOwn m.Block (sp + 0x190#64) .full sOut.state ∗
        ptsToUninit (sp + 0x530#64) (0x1d70 - 0x530) ∗
        MessageOwn (sp + 0x1d70#64) .full sOut.msg ∗
        ptsToUninit (sp + 0x1da0#64) (0x1f20 - 0x1da0) ∗
        SavedCalleeRegsOwn (rb0.sp - 0x60#64) rb0 ∗
        ptsToUninit sretPtr 0x48 ∗
        RustVecU8Own m.Block stateHdrPtr dqState stateBs ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
          (spqrSendTapeAfter F K stateBs tape) ∗
        m.Heap pa sa)
      (SendExitPost pl F K m.Heap m.Block sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape physAvail slotsAvail physNeed slotsNeed calleeStack rb0) := by
  dsimp only
  set sp := rb0.sp - 0x1f80#64
  have hcode := ctx_spqr_send_code hctx
  have hsp_al : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have h1d70_al : (sp + 0x1d70#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
  have h1d70_bnd : (sp + 0x1d70#64).toNat + 0x28 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  have h0ff0_al : (sp + 0xff0#64).toNat % 8 = 0 := by dsimp [sp]; bv_omega
  have h0ff0_bnd : (sp + 0xff0#64).toNat + 24 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  obtain ⟨hkey_none, hsend_ok⟩ := sendAfterStates_vn_le_zero hch_none hvn_some hle0 hnp
  have hout_lt : (CryptoVerification.LibsignalSpqrV1.Proto.encodeState
      { inner := some (.v1 sOut.state.into_pb)
        versionNegotiation := stPb.versionNegotiation
        chain := none }).length < 2 ^ 31 := by
    rw [hvn_some]; exact hout_len _ hsend_ok
  rw [hkey_none]
  unfold OptEsMovedRest; dsimp only
  refine reaches_pull ⌜rb.x21 = vecNoneNicheWord⌝ (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.pure_left fun hx21 => ?_
  have hrb_sp : regsOwn rb = regsOwn { rb with sp := sp } := by
    congr 1; cases rb; dsimp only at hsp_eq ⊢; subst hsp_eq; rfl
  rw [hrb_sp]
  -- Split `ptsToUninit sp 0x30` (`8 + 8 + 24 + 8`) and `[0x530..0x1d70)` (`[0x530..0xd90)`, `72` B, `[0xdd8..0x1d70)`)
  refine reaches_split_uninit sp 8 40 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_split_uninit (sp + 8#64) 8 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  rw [show (sp + 8#64) + 8#64 = sp + 0x10#64 by bv_omega]
  refine reaches_split_uninit (sp + 0x10#64) 0x18 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  rw [show (sp + 0x10#64) + 0x18#64 = sp + 0x28#64 by bv_omega]
  refine reaches_split_uninit (sp + 0x530#64) (0xd90 - 0x530) (0x1d70 - 0xd90) (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show (sp + 0x530#64) + BitVec.ofNat 64 (0xd90 - 0x530) = sp + 0xd90#64 by bv_omega]
  refine reaches_split_uninit (sp + 0xd90#64) 72 (0x1d70 - 0xdd8) (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [show (sp + 0xd90#64) + 72#64 = sp + 0xdd8#64 by bv_omega]
  refine reaches_pull (ptsToUninit (sp + 8#64) 8) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.materialize_uninit (sp + 8#64) 8 fun b08 hb08 => ?_
  refine reaches_pull (ptsToUninit (sp + 0x28#64) 8) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.materialize_uninit (sp + 0x28#64) 8 fun b28 hb28 => ?_
  refine reaches_pull (ptsToUninit (sp + 0xd90#64) 72) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.materialize_uninit (sp + 0xd90#64) 72 fun tail72 htail72 => ?_
  refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x0f84
  sym_branch hbne
  · rw [hx21] at hbne; simp [vecNoneNicheWord] at hbne
  · sym_steps to 0x0fa4
    refine reaches_entails_at
      (ptsToU64 (sp + 8#64) .full 1#64 ∗ ptsToU64 (sp + 0x28#64) .full 0#64)
      (SplitMsgKeyVecOwn m.Block (sp + 8#64) (sp + 0x28#64) 0#64 [])
      (by sep_frame; exact Entails.rfl) (splitMsgKeyVecOwn_empty m.Block (sp + 8#64) (sp + 0x28#64)) ?_
    refine reaches_entails_at (ptsTo (sp + 0xd90#64) .full tail72)
      (SplitOptChainPBOwn m.Block vecNoneNicheWord (sp + 0xd90#64) none)
      (by sep_frame; exact Entails.rfl) (splitOptChainPB_none_of_72 m.Block (sp + 0xd90#64) tail72 htail72) ?_
    refine reaches_to_ctx_regs ctx _ (by generalize ctx = c; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbF
    have hx22F : rbF.x22 = 0#64 := by dsimp [rbF]
    have hx23F : rbF.x23 = rb.x23 := by dsimp [rbF]
    have hx25F : rbF.x25 = vecNoneNicheWord := by dsimp [rbF]; rfl
    rw [← hx22F, ← hx23F, ← hx25F]
    refine Reaches.mono_pre ?_
      (send_serialize_0fa4_ok deps hpl hctx hrt_ctx sretPtr stateHdrPtr nextPtr dqState dqTape
        stateBs tape [] physAvail slotsAvail physNeed slotsNeed encodePhysNeed encodeSlotsNeed
        calleeStack pa sa rb0 rbF stPb none sOut 0#32 hbok_out
        (by dsimp [rbF]) hsp0_al hsp0_bnd (by dsimp [rbF]; exact hsimd)
        (by dsimp [rbF]; exact hx19) (by dsimp [rbF])
        (by dsimp [rbF]; exact hx26) (by dsimp [rbF]; exact hx28) (by dsimp [rbF]; exact hx29)
        (Or.inl (by dsimp [rbF]; exact hx21))
        hsret_al hsret_bnd hser_sn hipb_sn hpa_need hsa_need hpa_rem hsa_rem
        (by rw [heq_send, hsend_ok, ← hvn_some]; rfl) hout_lt hencode)
    sep_perm

end LibsignalBinary.Proofs.Cli.SpqrSendChainTail
