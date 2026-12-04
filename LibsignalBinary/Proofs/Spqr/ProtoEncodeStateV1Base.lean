/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1CBase

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` Stage 3 `V1State` Dispatch (`ProtoEncodeStateV1Base`)

Proves the `+0x6cc..+0x764` `V1State` header encoding and 11-way `pqRatchetEncodeToVecJtAtom`
jump-table dispatch (`state_v1_of_arms_6cc_ok`), parameterized by the 11 arm contracts, for
`LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 350000

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1Base

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs
  StackBelow regsOwn Reaches pers_dup sepConj_elim_right sepConj_mono_right
)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeMessage)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (
  prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  pqRatchetEncodeToVecAtom pqRatchetEncodeToVecJtAtom
  veneer_none_of_all reaches_with_roData SpqrByteVecCapOwn encodeMessage_length
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  encodeKey_3_lenDelim VecCapFacts
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  StateEncEnv V1Word0Spec SavedRegs144 EpilogueJoin
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1CBase (
  savedRegs144_upd savedRegs144_after reaches_to_frame
  reaches_restore_head reaches_rw_in_ctx bv64_cap_ne_len
  stateVecCap_open_byte stateVecCap_close_byte
)

attribute [local simp]
  prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30

/-- Uniform contract shape of each `V1State.InnerState` jump-table arm (`+0x768..+0xbfc`). -/
@[expose] def V1ArmOk {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (_env : StateEncEnv onExit pl ctx) (block : BitVec 64 → Nat → SepProp)
    (armOff : BitVec 64) (is : V1State.InnerState) : Prop :=
  ∀ (selfPtr outVecPtr bufPtr v1Word0 : BitVec 64) (dq : Dfrac)
    (cap extraStack : Nat) (curBs : List (BitVec 8))
    (rb r0 : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp),
    (rb.sp - 144#64).toNat % 16 = 0 →
    (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64 →
    selfPtr.toNat % 8 = 0 → selfPtr.toNat + 0x160 ≤ 2 ^ 64 →
    176 ≤ extraStack → VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap →
    curBs.length + (V1State.encodeRaw ⟨some is⟩).length ≤ cap →
    cap < 2 ^ 62 →
    V1Word0Spec ⟨some is⟩ v1Word0 → SavedRegs144 rb r0 →
    r0.x20 = selfPtr → r0.x21 = selfPtr + 0x80#64 →
    r0.x27 = outVecPtr → r0.x28 = v1Word0 →
    (∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) extraStack ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (curBs ++ V1State.encodeRaw ⟨some is⟩) ∗
          V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some is⟩ ∗ Frame) post) →
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + armOff)
      (ctx ∗ regsOwn r0 ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some is⟩ ∗ Frame) post

/-- Bundle of all 11 `V1State.InnerState` jump-table arm contracts. -/
structure V1ArmsBundle {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (env : StateEncEnv onExit pl ctx) (block : BitVec 64 → Nat → SepProp) : Prop where
  keys_unsampled : ∀ c, V1ArmOk pl ctx env block 0x768#64 (.keysUnsampled c)
  keys_sampled : ∀ c, V1ArmOk pl ctx env block 0xabc#64 (.keysSampled c)
  header_sent : ∀ c, V1ArmOk pl ctx env block 0x880#64 (.headerSent c)
  ct1_received : ∀ c, V1ArmOk pl ctx env block 0x9d8#64 (.ct1Received c)
  ek_sent_ct1_recv : ∀ c, V1ArmOk pl ctx env block 0x7b8#64 (.ekSentCt1Received c)
  no_header_recv : ∀ c, V1ArmOk pl ctx env block 0xb20#64 (.noHeaderReceived c)
  header_recv : ∀ c, V1ArmOk pl ctx env block 0xb5c#64 (.headerReceived c)
  ct1_sampled : ∀ c, V1ArmOk pl ctx env block 0xa3c#64 (.ct1Sampled c)
  ek_recv_ct1_sampled : ∀ c, V1ArmOk pl ctx env block 0xbfc#64 (.ekReceivedCt1Sampled c)
  ct1_ack : ∀ c, V1ArmOk pl ctx env block 0x81c#64 (.ct1Acknowledged c)
  ct2_sampled : ∀ c, V1ArmOk pl ctx env block 0xbc0#64 (.ct2Sampled c)

private theorem finish_jt_arm {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {env : StateEncEnv onExit pl ctx} {block : BitVec 64 → Nat → SepProp}
    {pc armOff selfPtr bufPtr v1Word0 : BitVec 64} {dq : Dfrac}
    {is : V1State.InnerState} {cap : Nat} {hdrBs : List (BitVec 8)}
    {rb r' : MachineRegs} {rest ro : SepProp} {post : BitVec 64 → SepProp}
    (outVecPtr : BitVec 64)
    (arm : V1ArmOk pl ctx env block armOff is)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) 176 ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (hdrBs ++ V1State.encodeRaw ⟨some is⟩) ∗
          V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some is⟩ ∗ rest) post)
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : hdrBs.length + (V1State.encodeRaw ⟨some is⟩).length ≤ cap)
    (hcap62 : cap < 2 ^ 62) (hw0 : V1Word0Spec ⟨some is⟩ v1Word0)
    (hpc : pc = pl.atomAddr pqRatchetEncodeToVecAtom.id + armOff)
    (hs' : SavedRegs144 rb r')
    (hx20 : r'.x20 = selfPtr) (hx21 : r'.x21 = selfPtr + 0x80#64)
    (hx27 : r'.x27 = outVecPtr) (hx28 : r'.x28 = v1Word0) :
    Reaches onExit pc
      (ctx ∗ regsOwn r' ∗ ro ∗ StackBelow (rb.sp - 144#64) 176 ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap hdrBs ∗
        V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some is⟩ ∗ rest) post :=
  hpc ▸ Reaches.mono_pre
    (sepConj_mono_right ctx (sepConj_mono_right (regsOwn r') (sepConj_elim_right ro _)))
    (arm selfPtr outVecPtr bufPtr v1Word0 dq cap 176 hdrBs rb r' rest post
      hsp0_al hsp0_bnd hself_al hself_bnd (Nat.le_refl 176) hvf hfit hcap62 hw0 hs'
      hx20 hx21 hx27 hx28 hk)

private theorem csel_xor_sign_7_of_ult_false {w : BitVec 64}
    (hult : BitVec.ult (w ^^^ 0x8000000000000000#64) 11#64 = false) :
    (if decide ((w ^^^ 0x8000000000000000#64) < 11#64) = true then
      w ^^^ 0x8000000000000000#64
     else BitVec.zeroExtend 64 (BitVec.truncate 32 7#64)) = 7#64 := by
  have hdec : decide ((w ^^^ 0x8000000000000000#64) < 11#64) = false := by
    rw [decide_eq_false_iff_not, BitVec.lt_def]
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not] at hult
    exact hult
  rw [hdec]; rfl

private theorem v1_word0_cmn2_false {is : V1State.InnerState} {w : BitVec 64}
    (hw : V1Word0Spec ⟨some is⟩ w) :
    (w + 2#64 == 0#64) = false := by
  rcases hw with ⟨_, hw2⟩
  cases is <;> dsimp only at hw2
  case ct1Sampled => exact hw2.1
  all_goals (subst hw2; decide)

private theorem state_v1_jt_740_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp} (arms : V1ArmsBundle pl ctx env block)
    (selfPtr outVecPtr bufPtr v1Word0 : BitVec 64) (dq : Dfrac)
    (is : V1State.InnerState) (cap : Nat) (hdrBs : List (BitVec 8))
    (rb r1 : MachineRegs) (rest : SepProp) {post : BitVec 64 → SepProp}
    (hsp0_al : (rb.sp - 144#64).toNat % 16 = 0)
    (hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit : hdrBs.length + (V1State.encodeRaw ⟨some is⟩).length ≤ cap)
    (hcap62 : cap < 2 ^ 62)
    (hw0 : V1Word0Spec ⟨some is⟩ v1Word0) (hs1 : SavedRegs144 rb r1)
    (hx20 : r1.x20 = selfPtr) (hx21 : r1.x21 = selfPtr + 0x80#64)
    (hx27 : r1.x27 = outVecPtr) (hx28 : r1.x28 = v1Word0)
    (hk : ∀ rEnd : MachineRegs, SavedRegs144 rb rEnd → rEnd.x27 = outVecPtr →
      Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
        (ctx ∗ regsOwn rEnd ∗ StackBelow (rb.sp - 144#64) 176 ∗
          SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap
            (hdrBs ++ V1State.encodeRaw ⟨some is⟩) ∗
          V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some is⟩ ∗ rest) post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x740#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow (rb.sp - 144#64) 176 ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap hdrBs ∗
        V1StatePBOwn block (selfPtr + 0x80#64) dq ⟨some is⟩ ∗ rest) post := by
  have hcode := env.code_self
  have hro := env.ro_jt
  have hsp := hs1.1
  conv => arg 3; arg 2; arg 1; rw [show r1 =
    { r1 with sp := rb.sp - 144#64, x20 := selfPtr, x21 := selfPtr + 0x80#64,
              x27 := outVecPtr, x28 := v1Word0 } by
    cases r1; dsimp at hsp hx20 hx21 hx27 hx28; subst hsp hx20 hx21 hx27 hx28; rfl]
  refine reaches_with_roData (by rw [pers_dup ctx]; sep_perm) hcode hro (fun _ _ _ => ?_)
  cases is with
  | keysUnsampled c =>
    have hw := hw0.2; dsimp only at hw; subst hw
    sym_steps to 0x764; sym_steps 1
    refine finish_jt_arm outVecPtr (arms.keys_unsampled c) hk
      hsp0_al hsp0_bnd hself_al hself_bnd hvf hfit hcap62 hw0 ?_ ?_ ?_ ?_ ?_ ?_
    · repeat rw [BitVec.add_assoc]; rfl
    · exact savedRegs144_upd hs1
    all_goals rfl
  | keysSampled c =>
    have hw := hw0.2; dsimp only at hw; subst hw
    sym_steps to 0x764; sym_steps 1
    refine finish_jt_arm outVecPtr (arms.keys_sampled c) hk
      hsp0_al hsp0_bnd hself_al hself_bnd hvf hfit hcap62 hw0 ?_ ?_ ?_ ?_ ?_ ?_
    · repeat rw [BitVec.add_assoc]; rfl
    · exact savedRegs144_upd hs1
    all_goals rfl
  | headerSent c =>
    have hw := hw0.2; dsimp only at hw; subst hw
    sym_steps to 0x764; sym_steps 1
    refine finish_jt_arm outVecPtr (arms.header_sent c) hk
      hsp0_al hsp0_bnd hself_al hself_bnd hvf hfit hcap62 hw0 ?_ ?_ ?_ ?_ ?_ ?_
    · repeat rw [BitVec.add_assoc]; rfl
    · exact savedRegs144_upd hs1
    all_goals rfl
  | ct1Received c =>
    have hw := hw0.2; dsimp only at hw; subst hw
    sym_steps to 0x764; sym_steps 1
    refine finish_jt_arm outVecPtr (arms.ct1_received c) hk
      hsp0_al hsp0_bnd hself_al hself_bnd hvf hfit hcap62 hw0 ?_ ?_ ?_ ?_ ?_ ?_
    · repeat rw [BitVec.add_assoc]; rfl
    · exact savedRegs144_upd hs1
    all_goals rfl
  | ekSentCt1Received c =>
    have hw := hw0.2; dsimp only at hw; subst hw
    sym_steps to 0x764; sym_steps 1
    refine finish_jt_arm outVecPtr (arms.ek_sent_ct1_recv c) hk
      hsp0_al hsp0_bnd hself_al hself_bnd hvf hfit hcap62 hw0 ?_ ?_ ?_ ?_ ?_ ?_
    · repeat rw [BitVec.add_assoc]; rfl
    · exact savedRegs144_upd hs1
    all_goals rfl
  | noHeaderReceived c =>
    have hw := hw0.2; dsimp only at hw; subst hw
    sym_steps to 0x764; sym_steps 1
    refine finish_jt_arm outVecPtr (arms.no_header_recv c) hk
      hsp0_al hsp0_bnd hself_al hself_bnd hvf hfit hcap62 hw0 ?_ ?_ ?_ ?_ ?_ ?_
    · repeat rw [BitVec.add_assoc]; rfl
    · exact savedRegs144_upd hs1
    all_goals rfl
  | headerReceived c =>
    have hw := hw0.2; dsimp only at hw; subst hw
    sym_steps to 0x764; sym_steps 1
    refine finish_jt_arm outVecPtr (arms.header_recv c) hk
      hsp0_al hsp0_bnd hself_al hself_bnd hvf hfit hcap62 hw0 ?_ ?_ ?_ ?_ ?_ ?_
    · repeat rw [BitVec.add_assoc]; rfl
    · exact savedRegs144_upd hs1
    all_goals rfl
  | ct1Sampled c =>
    rcases hw0.2 with ⟨_, hult, _⟩
    sym_steps to 0x750
    (conv in regsOwn _ => rw [csel_xor_sign_7_of_ult_false hult])
    sym_steps to 0x764; sym_steps 1
    refine finish_jt_arm outVecPtr (arms.ct1_sampled c) hk
      hsp0_al hsp0_bnd hself_al hself_bnd hvf hfit hcap62 hw0 ?_ ?_ ?_ ?_ ?_ ?_
    · repeat rw [BitVec.add_assoc]; rfl
    · exact savedRegs144_upd hs1
    all_goals rfl
  | ekReceivedCt1Sampled c =>
    have hw := hw0.2; dsimp only at hw; subst hw
    sym_steps to 0x764; sym_steps 1
    refine finish_jt_arm outVecPtr (arms.ek_recv_ct1_sampled c) hk
      hsp0_al hsp0_bnd hself_al hself_bnd hvf hfit hcap62 hw0 ?_ ?_ ?_ ?_ ?_ ?_
    · repeat rw [BitVec.add_assoc]; rfl
    · exact savedRegs144_upd hs1
    all_goals rfl
  | ct1Acknowledged c =>
    have hw := hw0.2; dsimp only at hw; subst hw
    sym_steps to 0x764; sym_steps 1
    refine finish_jt_arm outVecPtr (arms.ct1_ack c) hk
      hsp0_al hsp0_bnd hself_al hself_bnd hvf hfit hcap62 hw0 ?_ ?_ ?_ ?_ ?_ ?_
    · repeat rw [BitVec.add_assoc]; rfl
    · exact savedRegs144_upd hs1
    all_goals rfl
  | ct2Sampled c =>
    have hw := hw0.2; dsimp only at hw; subst hw
    sym_steps to 0x764; sym_steps 1
    refine finish_jt_arm outVecPtr (arms.ct2_sampled c) hk
      hsp0_al hsp0_bnd hself_al hself_bnd hvf hfit hcap62 hw0 ?_ ?_ ?_ ?_ ?_ ?_
    · repeat rw [BitVec.add_assoc]; rfl
    · exact savedRegs144_upd hs1
    all_goals rfl

/-- Full Stage 3 `V1State` encoder (`+0x6cc..+0x710`) given all 11 arm contracts. -/
theorem state_v1_of_arms_6cc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp} (arms : V1ArmsBundle pl ctx env block)
    (selfPtr outVecPtr : BitVec 64) (dq : Dfrac) (cap : Nat)
    (v : V1State) (bufPtr innerWord0 : BitVec 64) (curBs : List (BitVec 8))
    (rb r6cc : MachineRegs) (rest : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 144 + 176 ≤ rb.sp.toNat)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hvf : VecCapFacts (rb.sp - 144#64 + 0x18#64) bufPtr cap)
    (hfit_eq : curBs.length + (encodeMessage V1State.encodeRaw 3#32 v).length = cap)
    (hcap62 : cap < 2 ^ 62) (hw0 : V1Word0Spec v innerWord0) (hs6 : SavedRegs144 rb r6cc)
    (hx20 : r6cc.x20 = selfPtr) (hx21 : r6cc.x21 = selfPtr + 0x80#64)
    (hx27 : r6cc.x27 = outVecPtr) (hx28 : r6cc.x28 = innerWord0)
    (hj : EpilogueJoin (onExit := onExit) pl ctx rb outVecPtr bufPtr cap
      (curBs ++ encodeMessage V1State.encodeRaw 3#32 v)
      (V1StatePBOwn block (selfPtr + 0x80#64) dq v) rest post) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x6cc#64)
      (ctx ∗ regsOwn r6cc ∗ StackBelow (rb.sp - 144#64) 176 ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap curBs ∗
        V1StatePBOwn block (selfPtr + 0x80#64) dq v ∗ rest) post := by
  have hcode := env.code_self
  have hv6fc := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x6fc)
  have hv704 := veneer_none_of_all env.hpl.ven_encode_to_vec (off := 0x704)
  have hsp0_val : (rb.sp - 144#64).toNat = rb.sp.toNat - 144 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 144 ≤ rb.sp.toNat; omega)
  have hsp0_al : (rb.sp - 144#64).toNat % 16 = 0 := by rw [hsp0_val]; omega
  have hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64 := by have := rb.sp.isLt; omega
  have hv_fit : V1State.encodedLen v < 2 ^ 63 := by
    have hml := encodeMessage_length V1State.encodeRaw 3#32 v ⟨by decide, by decide⟩
    dsimp only [V1State.encodedLen]; omega
  have hmsg_eq : encodeMessage V1State.encodeRaw 3#32 v =
      [0x1a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.encodedLen v)) ++ V1State.encodeRaw v := by
    unfold encodeMessage V1State.encodedLen; rw [encodeKey_3_lenDelim]
  have hfit : curBs.length + 1 +
      (encodeVarint (BitVec.ofNat 64 (V1State.encodedLen v))).length +
      (V1State.encodeRaw v).length = cap := by
    simpa only [hmsg_eq, List.length_append, List.length_singleton, Nat.add_assoc] using hfit_eq
  have hcap63 := hvf.2.1
  have _ : (curBs ++ [0x1a#8]).length +
      (encodeVarint (BitVec.ofNat 64 (V1State.encodedLen v))).length ≤ cap := by
    rw [List.length_append, List.length_singleton]; omega
  have hcmn3_f := hw0.1
  have hsp6 := hs6.1
  conv => arg 3; arg 2; arg 1; rw [show r6cc =
    { r6cc with sp := rb.sp - 144#64, x20 := selfPtr, x21 := selfPtr + 0x80#64,
                x27 := outVecPtr, x28 := innerWord0 } by
    cases r6cc; dsimp at hsp6 hx20 hx21 hx27 hx28; subst hsp6 hx20 hx21 hx27 hx28; rfl]
  refine reaches_rw_in_ctx (stateVecCap_open_byte curBs hvf (by omega))
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps; sym_branch hcap_eq
  · exact False.elim (Bool.false_ne_true ((bv64_cap_ne_len (by omega) hvf.2.1).symm.trans hcap_eq))
  · sym_steps
    sep_rw [stateVecCap_close_byte curBs 0x1a#8 hvf (by omega)]
    apply reaches_restore_head
    sym_call (env.comp.enc_len_v1_state block (selfPtr + 0x80#64) dq v)
    have hcs1 := hcs; have hs1 := savedRegs144_after hs6 hcs1
    sym_open_inv as ⟨hx0_len⟩; (conv => arg 3; arg 2; arg 1; rw [hx0_len]); sym_steps
    sym_call (env.enc_varint_ok (BitVec.ofNat 64 (V1State.encodedLen v))
      (rb.sp - 144#64 + 0x18#64) bufPtr cap (curBs ++ [0x1a#8]))
    have hcs2 := hcs; have hs2 := savedRegs144_after hs1 hcs2
    let hdrBs := (curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.encodedLen v))
    rcases v with ⟨optIs⟩
    cases optIs with
    | none =>
      have hw_none := hw0.2; dsimp only at hw_none
      conv => arg 3; arg 2; arg 1; rw [hw_none]
      sym_steps to 0x710
      have hhdr_eq : hdrBs = curBs ++ encodeMessage V1State.encodeRaw 3#32 ⟨none⟩ := by
        dsimp only [hdrBs]; rw [hmsg_eq]; dsimp only [V1State.encodeRaw]; rw [List.append_nil]
        simp [List.append_assoc]
      exact reaches_to_frame ⟨_, hj _ (savedRegs144_upd hs2) rfl,
        by dsimp only [hdrBs] at hhdr_eq; rw [← hhdr_eq]; sep_perm⟩
    | some is =>
      sym_steps; sym_branch hne2
      · exact reaches_to_frame ⟨_, state_v1_jt_740_ok env arms selfPtr outVecPtr bufPtr
          innerWord0 dq is cap hdrBs rb _ rest hsp0_al hsp0_bnd hself_al hself_bnd hvf
          (by dsimp only [hdrBs]; rw [List.length_append, List.length_append, List.length_singleton]; omega)
          hcap62 hw0 (savedRegs144_upd hs2) rfl rfl rfl rfl
          (fun rEnd hsEnd h27E => reaches_to_frame ⟨_, hj rEnd hsEnd h27E, by
            have hfull_eq : hdrBs ++ V1State.encodeRaw ⟨some is⟩ =
                curBs ++ encodeMessage V1State.encodeRaw 3#32 ⟨some is⟩ := by
              dsimp only [hdrBs]; rw [hmsg_eq]; simp [List.append_assoc]
            rw [hfull_eq]; sep_perm⟩), by sep_perm⟩
      · have hne : innerWord0 + 2#64 ≠ 0#64 := beq_eq_false_iff_ne.mp (v1_word0_cmn2_false hw0)
        exfalso; simp [hne] at hne2

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1Base
