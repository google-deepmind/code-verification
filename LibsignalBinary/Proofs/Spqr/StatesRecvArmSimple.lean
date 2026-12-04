/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleAux -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleKeysHdr
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleHdr
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleCt2
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleEkSub
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleEkCore

/-!
# SPQR v1.6.0 `States::recv` Simple Arms (`StatesRecvArmSimple`)

Top-level ARM64 separation-logic proofs for the four simple arms of `States::recv`
(`keysUnsampled`, `headerReceived`, `ct2Sampled`, `ekReceivedCt1Sampled`) plus the standalone
`SplitCt1AckMsgOwn` `.ct1Ack b` theorem in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSimple

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac SepPersistent Entails MachineRegs AbiCallOk
  ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn Reaches
  sepExists_intro pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Epoch MlKem Message States spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (ChunkOwn MessageOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (StatesOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom statesRecvSpec)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx LogFilterOff StatesWf
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  reaches_open_exists reaches_pure_focus
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (shiftAtomPl)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleAux (
  codeCtx_statesRecv reaches_subAtom_focus
  MsgPayloadOwn messageOwn_eq RecvPostOut Words448InRegs
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleEkSub (
  ekRecvDispSubAtom ekRecvDispSubAtom_ok reaches_bind_regs
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleEkCore (ekRecv_core_ok)

/-! ## 1. Re-Exports of Theorems 1–3 (`keysUnsampled`, `headerReceived`, `ct2Sampled`) -/

theorem arm_keysUnsampled_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hwf : StatesWf (.keysUnsampled s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.keysUnsampled s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.keysUnsampled s))
        (statesRecvSlotsNeed deps contracts (.keysUnsampled s))
        (statesRecvStackNeed deps contracts)) :=
  StatesRecvArmSimpleKeysHdr.arm_keysUnsampled_ok deps contracts outPtr selfPtr msgPtr dqMsg dqLog
    logVal s msg physAvail slotsAvail hctx hpl hwf

theorem arm_headerReceived_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hwf : StatesWf (.headerReceived s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.headerReceived s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.headerReceived s))
        (statesRecvSlotsNeed deps contracts (.headerReceived s))
        (statesRecvStackNeed deps contracts)) :=
  StatesRecvArmSimpleHdr.arm_headerReceived_ok deps contracts outPtr selfPtr msgPtr dqMsg dqLog
    logVal s msg physAvail slotsAvail hctx hpl hwf

theorem arm_ct2Sampled_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hwf : StatesWf (.ct2Sampled s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct2Sampled s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ct2Sampled s))
        (statesRecvSlotsNeed deps contracts (.ct2Sampled s))
        (statesRecvStackNeed deps contracts)) :=
  StatesRecvArmSimpleCt2.arm_ct2Sampled_ok deps contracts outPtr selfPtr msgPtr dqMsg dqLog
    logVal s msg physAvail slotsAvail hctx hpl hwf


/-! ## 4. Theorem 4: `arm_ekReceivedCt1Sampled_ok` (`tagWord = 10#64`, `0x0964`) -/

private theorem ekRecv_non_ack_recv_eq {F : ShaCompress} {K : MlKem}
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (heq : msg.epoch = s.uc.epoch)
    (hno : (match msg.payload with | .ct1Ack true => true | .ekCt1Ack _ => true | _ => false) = false) :
    States.recv K (.ekReceivedCt1Sampled s) msg = .ok { key := none, state := .ekReceivedCt1Sampled s } := by
  rcases msg with ⟨ep, pay⟩; dsimp only at heq hno ⊢
  have hlt1 : ¬ (ep > s.epoch) := by
    change ¬ (s.uc.epoch < ep); rw [heq]; exact BitVec.lt_irrefl _
  have hlt2 : ¬ (ep < s.epoch) := by
    change ¬ (ep < s.uc.epoch); rw [heq]; exact BitVec.lt_irrefl _
  dsimp only [States.recv]; simp only [hlt1, hlt2, ↓reduceIte]
  cases pay with
  | ct1Ack b => cases b <;> cases hno; rfl
  | ekCt1Ack _ => cases hno
  | _ => rfl

private theorem disp_non_ack_tag {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {postGoal : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (rEq : MachineRegs) (msgPtr : BitVec 64) (dqMsg : Dfrac) (tag : BitVec 8)
    (rest inv P0 : SepProp)
    (hx23 : rEq.x23 = msgPtr)
    (htag : tag = 0#8 ∨ tag = 1#8 ∨ tag = 2#8 ∨ tag = 5#8 ∨ tag = 6#8)
    (hk : ∀ rS : MachineRegs,
      rS.sp = rEq.sp → rS.x1 = rEq.x1 → rS.x2 = rEq.x2 →
      rS.x12 = rEq.x12 → rS.x19 = rEq.x19 → rS.x27 = rEq.x27 → rS.x28 = rEq.x28 →
      (∀ u, Words448InRegs rEq u.w72 u.w8 u → Words448InRegs rS u.w72 u.w8 u) →
      Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x1ac8#64)
        (ctx ∗ regsOwn rS ∗ (ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ rest) ∗ inv) postGoal)
    (hperm : P0 ⊢ ctx ∗ regsOwn rEq ∗ (ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ rest) ∗ inv := by sep_frame) :
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x1838#64) P0 postGoal := by
  refine Reaches.mono_pre hperm ?_
  have hr : rEq = { rEq with x23 := msgPtr } := by cases rEq; dsimp only at hx23 ⊢; subst hx23; rfl
  rw [hr]
  refine reaches_subAtom_focus statesRecvAtom ekRecvDispSubAtom 0x1838 0 hcode rfl
    ekRecvDispSubAtom_ok fun hsub _ _ => ?_
  have hpc_1ac8 : (shiftAtomPl pl statesRecvAtom.id ekRecvDispSubAtom.id 0x1838).atomAddr
      ekRecvDispSubAtom.id + 0x290#64 = pl.atomAddr statesRecvAtom.id + 0x1ac8#64 := by
    rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rcases htag with rfl | rfl | rfl | rfl | rfl
  all_goals
    sym_steps 5; refine reaches_bind_regs fun rCur hrCur => ?_; rw [hpc_1ac8]
    exact Reaches.mono_pre (by sep_frame)
      (hk rCur (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        (fun u hu => by rw [hrCur]; exact hu))

theorem arm_ekReceivedCt1Sampled_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.ekReceivedCt1Sampled s))
    (hno_ack : ∀ b, msg.payload ≠ .ct1Ack b) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ekReceivedCt1Sampled s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
        (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s))
        (statesRecvStackNeed deps contracts)) := by
  have hcode := codeCtx_statesRecv hctx
  refine ekRecv_core_ok deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal s msg
    (MessageOwn msgPtr dqMsg msg) (MsgPayloadOwn msgPtr dqMsg msg.payload)
    physAvail slotsAvail hctx hpl (messageOwn_eq msgPtr dqMsg msg) ?_
  intro rb rEq postGoal invEq heq _ _ hx23 hself hack
  cases hpay : msg.payload with
  | ct1Ack b => exact False.elim (hno_ack b hpay)
  | ekCt1Ack c =>
    unfold MsgPayloadOwn; dsimp only
    refine reaches_open_exists fun p0 => ?_
    refine reaches_open_exists fun p1 => ?_
    refine reaches_pure_focus (φ := p0.length = 1 ∧ p1.length = 4) (hperm := by sep_frame; try exact Entails.rfl) fun hp01 => ?_
    have hr : rEq = { rEq with x23 := msgPtr } := by cases rEq; dsimp only at hx23 ⊢; subst hx23; rfl
    rw [hr]
    refine reaches_subAtom_focus statesRecvAtom ekRecvDispSubAtom 0x1838 0 hcode rfl
      ekRecvDispSubAtom_ok fun hsub _ _ => ?_
    sym_steps 3
    refine reaches_bind_regs fun rCur hrCur => ?_
    have hpc_1858 : (shiftAtomPl pl statesRecvAtom.id ekRecvDispSubAtom.id 0x1838).atomAddr
        ekRecvDispSubAtom.id + 0x20#64 = pl.atomAddr statesRecvAtom.id + 0x1858#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc_1858]
    have hpack_pay :
        (ptsToU8 (msgPtr + 8#64) dqMsg 3#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
         ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢
        MsgPayloadOwn msgPtr dqMsg msg.payload := by
      unfold MsgPayloadOwn; simp only [hpay]
      exact Entails.trans (pure_sepConj_intro_left hp01 Entails.rfl)
        (Entails.trans (sepExists_intro (fun q1 => ⌜p0.length = 1 ∧ q1.length = 4⌝ ∗
          ptsToU8 (msgPtr + 8#64) dqMsg 3#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
          ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg q1) p1)
          (sepExists_intro (fun q0 => ∃ₛ q1, ⌜q0.length = 1 ∧ q1.length = 4⌝ ∗
            ptsToU8 (msgPtr + 8#64) dqMsg 3#8 ∗ ptsTo (msgPtr + 9#64) dqMsg q0 ∗
            ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg q1) p0))
    exact Reaches.mono_pre (by sep_rw [hpack_pay]; sep_frame)
      (hack (by simp [hpay]) rCur (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        (fun u hu => by rw [hrCur]; exact hu))
  | none =>
    have hrecv := ekRecv_non_ack_recv_eq (K := K) s msg heq (by simp [hpay])
    unfold MsgPayloadOwn; dsimp only
    refine reaches_open_exists fun tl => ?_
    refine reaches_pure_focus (φ := tl.length = 39) (hperm := by sep_frame; try exact Entails.rfl) fun htl => ?_
    refine disp_non_ack_tag hcode rEq msgPtr dqMsg 0#8 (ptsTo (msgPtr + 9#64) dqMsg tl) invEq _ hx23 (Or.inl rfl) ?_
    intro rS h1 h2 h3 h4 h5 h6 h7 h8
    have hpack_pay : (ptsToU8 (msgPtr + 8#64) dqMsg 0#8 ∗ ptsTo (msgPtr + 9#64) dqMsg tl) ⊢ MsgPayloadOwn msgPtr dqMsg msg.payload := by
      unfold MsgPayloadOwn; simp only [hpay]
      exact Entails.trans (pure_sepConj_intro_left htl Entails.rfl)
        (sepExists_intro (fun q => ⌜q.length = 39⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 0#8 ∗ ptsTo (msgPtr + 9#64) dqMsg q) tl)
    exact Reaches.mono_pre (by sep_rw [hpack_pay]; sep_frame) (hself hrecv rS h1 h2 h3 h4 h5 h6 h7 h8)
  | hdr c =>
    have hrecv := ekRecv_non_ack_recv_eq (K := K) s msg heq (by simp [hpay])
    unfold MsgPayloadOwn; dsimp only
    refine reaches_open_exists fun p0 => ?_; refine reaches_open_exists fun p1 => ?_
    refine reaches_pure_focus (φ := p0.length = 1 ∧ p1.length = 4) (hperm := by sep_frame; try exact Entails.rfl) fun hp01 => ?_
    refine disp_non_ack_tag hcode rEq msgPtr dqMsg 1#8
      (ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1)
      invEq _ hx23 (Or.inr (Or.inl rfl)) ?_
    intro rS h1 h2 h3 h4 h5 h6 h7 h8
    have hpack_pay :
        (ptsToU8 (msgPtr + 8#64) dqMsg 1#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
         ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢ MsgPayloadOwn msgPtr dqMsg msg.payload := by
      unfold MsgPayloadOwn; simp only [hpay]
      exact Entails.trans (pure_sepConj_intro_left hp01 Entails.rfl)
        (Entails.trans (sepExists_intro (fun q1 => ⌜p0.length = 1 ∧ q1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 1#8 ∗
          ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg q1) p1)
          (sepExists_intro (fun q0 => ∃ₛ q1, ⌜q0.length = 1 ∧ q1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 1#8 ∗
            ptsTo (msgPtr + 9#64) dqMsg q0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg q1) p0))
    exact Reaches.mono_pre (by sep_rw [hpack_pay]; sep_frame) (hself hrecv rS h1 h2 h3 h4 h5 h6 h7 h8)
  | ek c =>
    have hrecv := ekRecv_non_ack_recv_eq (K := K) s msg heq (by simp [hpay])
    unfold MsgPayloadOwn; dsimp only
    refine reaches_open_exists fun p0 => ?_; refine reaches_open_exists fun p1 => ?_
    refine reaches_pure_focus (φ := p0.length = 1 ∧ p1.length = 4) (hperm := by sep_frame; try exact Entails.rfl) fun hp01 => ?_
    refine disp_non_ack_tag hcode rEq msgPtr dqMsg 2#8
      (ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1)
      invEq _ hx23 (Or.inr (Or.inr (Or.inl rfl))) ?_
    intro rS h1 h2 h3 h4 h5 h6 h7 h8
    have hpack_pay :
        (ptsToU8 (msgPtr + 8#64) dqMsg 2#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
         ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢ MsgPayloadOwn msgPtr dqMsg msg.payload := by
      unfold MsgPayloadOwn; simp only [hpay]
      exact Entails.trans (pure_sepConj_intro_left hp01 Entails.rfl)
        (Entails.trans (sepExists_intro (fun q1 => ⌜p0.length = 1 ∧ q1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 2#8 ∗
          ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg q1) p1)
          (sepExists_intro (fun q0 => ∃ₛ q1, ⌜q0.length = 1 ∧ q1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 2#8 ∗
            ptsTo (msgPtr + 9#64) dqMsg q0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg q1) p0))
    exact Reaches.mono_pre (by sep_rw [hpack_pay]; sep_frame) (hself hrecv rS h1 h2 h3 h4 h5 h6 h7 h8)
  | ct1 c =>
    have hrecv := ekRecv_non_ack_recv_eq (K := K) s msg heq (by simp [hpay])
    unfold MsgPayloadOwn; dsimp only
    refine reaches_open_exists fun p0 => ?_; refine reaches_open_exists fun p1 => ?_
    refine reaches_pure_focus (φ := p0.length = 1 ∧ p1.length = 4) (hperm := by sep_frame; try exact Entails.rfl) fun hp01 => ?_
    refine disp_non_ack_tag hcode rEq msgPtr dqMsg 5#8
      (ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1)
      invEq _ hx23 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ?_
    intro rS h1 h2 h3 h4 h5 h6 h7 h8
    have hpack_pay :
        (ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
         ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢ MsgPayloadOwn msgPtr dqMsg msg.payload := by
      unfold MsgPayloadOwn; simp only [hpay]
      exact Entails.trans (pure_sepConj_intro_left hp01 Entails.rfl)
        (Entails.trans (sepExists_intro (fun q1 => ⌜p0.length = 1 ∧ q1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗
          ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg q1) p1)
          (sepExists_intro (fun q0 => ∃ₛ q1, ⌜q0.length = 1 ∧ q1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗
            ptsTo (msgPtr + 9#64) dqMsg q0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg q1) p0))
    exact Reaches.mono_pre (by sep_rw [hpack_pay]; sep_frame) (hself hrecv rS h1 h2 h3 h4 h5 h6 h7 h8)
  | ct2 c =>
    have hrecv := ekRecv_non_ack_recv_eq (K := K) s msg heq (by simp [hpay])
    unfold MsgPayloadOwn; dsimp only
    refine reaches_open_exists fun p0 => ?_; refine reaches_open_exists fun p1 => ?_
    refine reaches_pure_focus (φ := p0.length = 1 ∧ p1.length = 4) (hperm := by sep_frame; try exact Entails.rfl) fun hp01 => ?_
    refine disp_non_ack_tag hcode rEq msgPtr dqMsg 6#8
      (ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1)
      invEq _ hx23 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) ?_
    intro rS h1 h2 h3 h4 h5 h6 h7 h8
    have hpack_pay :
        (ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
         ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢ MsgPayloadOwn msgPtr dqMsg msg.payload := by
      unfold MsgPayloadOwn; simp only [hpay]
      exact Entails.trans (pure_sepConj_intro_left hp01 Entails.rfl)
        (Entails.trans (sepExists_intro (fun q1 => ⌜p0.length = 1 ∧ q1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗
          ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg q1) p1)
          (sepExists_intro (fun q0 => ∃ₛ q1, ⌜q0.length = 1 ∧ q1.length = 4⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 6#8 ∗
            ptsTo (msgPtr + 9#64) dqMsg q0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg q1) p0))
    exact Reaches.mono_pre (by sep_rw [hpack_pay]; sep_frame) (hself hrecv rS h1 h2 h3 h4 h5 h6 h7 h8)

/-! ## 5. Theorem 5: `SplitCt1AckMsgOwn` & `arm_ekReceivedCt1Sampled_ct1Ack_reaches` -/

/-- `Message` ownership for `msg = ⟨ep, .ct1Ack b⟩` with the boolean byte at `+0x09` exposed
(`1#8` for `true`, `0#8` for `false`, `38` B trailing padding at `+0x0a..+0x30`). -/
@[expose] def SplitCt1AckMsgOwn (msgPtr : BitVec 64) (dqMsg : Dfrac)
    (ep : Epoch) (b : Bool) (tail38 : List (BitVec 8)) : SepProp :=
  ⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗
  ptsToU64 msgPtr dqMsg ep ∗
  (⌜tail38.length = 38⌝ ∗
   ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗
   ptsToU8 (msgPtr + 9#64) dqMsg (if b then 1#8 else 0#8) ∗
   ptsTo (msgPtr + 0x0a#64) dqMsg tail38)

private theorem splitCt1AckMsgOwn_eq (msgPtr : BitVec 64) (dqMsg : Dfrac)
    (ep : Epoch) (b : Bool) (tail38 : List (BitVec 8)) :
    SplitCt1AckMsgOwn msgPtr dqMsg ep b tail38 =
      (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg ep ∗
       (⌜tail38.length = 38⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗
        ptsToU8 (msgPtr + 9#64) dqMsg (if b then 1#8 else 0#8) ∗
        ptsTo (msgPtr + 0x0a#64) dqMsg tail38)) := rfl

theorem arm_ekReceivedCt1Sampled_ct1Ack_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (b : Bool) (tail38 : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.ekReceivedCt1Sampled s)) :
    let msg : Message spqrPolyApi := { epoch := ep, payload := .ct1Ack b }
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      { stackNeed := statesRecvStackNeed deps contracts
        pre := fun rb =>
          ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧
            outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 960 ≤ 2 ^ 64 ∧
            selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 928 ≤ 2 ^ 64 ∧
            msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 48 ≤ 2 ^ 64 ∧
            !(States.recv K (.ekReceivedCt1Sampled s) msg).isPanic ∧
            statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s) ≤ physAvail ∧
            statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s) ≤ slotsAvail⌝ ∗
          ptsToUninit outPtr 960 ∗ StatesOwn m.Block selfPtr .full (.ekReceivedCt1Sampled s) ∗
          SplitCt1AckMsgOwn msgPtr dqMsg ep b tail38 ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal
        post := fun _ _ =>
          RecvPostOut m.Heap m.Block outPtr selfPtr (States.recv K (.ekReceivedCt1Sampled s) msg)
            (SplitCt1AckMsgOwn msgPtr dqMsg ep b tail38)
            (LogFilterOff pl dqLog logVal) physAvail slotsAvail
            (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
            (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s)) } := by
  dsimp only
  have hcode := codeCtx_statesRecv hctx
  let msg : Message spqrPolyApi := { epoch := ep, payload := .ct1Ack b }
  let msgTail := ⌜tail38.length = 38⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗
    ptsToU8 (msgPtr + 9#64) dqMsg (if b then 1#8 else 0#8) ∗ ptsTo (msgPtr + 0x0a#64) dqMsg tail38
  refine ekRecv_core_ok deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal s msg
    (SplitCt1AckMsgOwn msgPtr dqMsg ep b tail38) msgTail
    physAvail slotsAvail hctx hpl (splitCt1AckMsgOwn_eq msgPtr dqMsg ep b tail38) ?_
  intro rb rEq postGoal invEq heq _ _ hx23 hself hack
  dsimp only [msgTail]
  refine reaches_pure_focus (φ := tail38.length = 38) (hperm := by sep_frame; try exact Entails.rfl) fun htl38 => ?_
  have hr : rEq = { rEq with x23 := msgPtr } := by cases rEq; dsimp only at hx23 ⊢; subst hx23; rfl
  rw [hr]
  refine reaches_subAtom_focus statesRecvAtom ekRecvDispSubAtom 0x1838 0 hcode rfl
    ekRecvDispSubAtom_ok fun hsub _ _ => ?_
  cases b with
  | true =>
    simp only [↓reduceIte]
    sym_steps 8
    refine reaches_bind_regs fun rCur hrCur => ?_
    have hpc_1858 : (shiftAtomPl pl statesRecvAtom.id ekRecvDispSubAtom.id 0x1838).atomAddr
        ekRecvDispSubAtom.id + 0x20#64 = pl.atomAddr statesRecvAtom.id + 0x1858#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc_1858]
    exact Reaches.mono_pre
      (by dsimp only [msgTail]; simp only [↓reduceIte]
          exact Entails.trans (pure_sepConj_intro_left htl38 Entails.rfl) (by sep_frame))
      (hack rfl rCur (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        (fun u hu => by rw [hrCur]; exact hu))
  | false =>
    have hrecv := ekRecv_non_ack_recv_eq (K := K) s msg heq rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    sym_steps 8
    refine reaches_bind_regs fun rCur hrCur => ?_
    have hpc_1ac8 : (shiftAtomPl pl statesRecvAtom.id ekRecvDispSubAtom.id 0x1838).atomAddr
        ekRecvDispSubAtom.id + 0x290#64 = pl.atomAddr statesRecvAtom.id + 0x1ac8#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc_1ac8]
    exact Reaches.mono_pre
      (by dsimp only [msgTail]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact Entails.trans (pure_sepConj_intro_left htl38 Entails.rfl) (by sep_frame))
      (hself hrecv rCur (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        (fun u hu => by rw [hrCur]; exact hu))

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSimple
