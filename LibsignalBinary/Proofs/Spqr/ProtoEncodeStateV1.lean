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
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1A
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1B
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1C
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1D
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1E
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1Base

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` Stage 3 `V1State` Assembly (`ProtoEncodeStateV1`)

Instantiates `V1ArmsBundle` with all 11 proven `V1State.InnerState` jump-table arms (`V1A`–`V1E`)
to export `state_v1_6cc_ok` (`+0x6cc..+0x710`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1

open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac MachineRegs StackBelow regsOwn Reaches)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeMessage)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  pqRatchetEncodeToVecAtom SpqrByteVecCapOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (VecCapFacts)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (
  StateEncEnv V1Word0Spec SavedRegs144 EpilogueJoin
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1A (
  v1_arm_keys_unsampled_768_ok v1_arm_ct1_sampled_a3c_ok
  v1_arm_ct1_received_9d8_ok v1_arm_ek_sent_ct1_recv_7b8_ok
  v1_arm_ct1_ack_81c_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1B (
  v1_arm_header_sent_880_ok v1_arm_no_header_recv_b20_ok v1_arm_ct2_sampled_bc0_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1C (v1_arm_header_recv_b5c_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1D (v1_arm_keys_sampled_abc_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1E (v1_arm_ek_recv_ct1_sampled_bfc_ok)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1Base (
  V1ArmsBundle state_v1_of_arms_6cc_ok
)

private theorem mk_v1_arms_bundle {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    (block : BitVec 64 → Nat → SepProp) :
    V1ArmsBundle pl ctx env block where
  keys_unsampled c selfPtr outVecPtr bufPtr v1Word0 dq cap extraStack curBs rb r0 Frame post :=
    v1_arm_keys_unsampled_768_ok (block := block) (post := post)
      env selfPtr outVecPtr bufPtr v1Word0 dq c cap extraStack curBs rb r0 Frame
  keys_sampled c selfPtr outVecPtr bufPtr v1Word0 dq cap extraStack curBs rb r0 Frame post :=
    v1_arm_keys_sampled_abc_ok (block := block) (post := post)
      env selfPtr outVecPtr bufPtr v1Word0 dq c cap extraStack curBs rb r0 Frame
  header_sent c selfPtr outVecPtr bufPtr v1Word0 dq cap extraStack curBs rb r0 Frame post :=
    v1_arm_header_sent_880_ok (block := block) (post := post)
      env selfPtr outVecPtr bufPtr v1Word0 dq c cap extraStack curBs rb r0 Frame
  ct1_received c selfPtr outVecPtr bufPtr v1Word0 dq cap extraStack curBs rb r0 Frame post :=
    v1_arm_ct1_received_9d8_ok (block := block) (post := post)
      env selfPtr outVecPtr bufPtr v1Word0 dq c cap extraStack curBs rb r0 Frame
  ek_sent_ct1_recv c selfPtr outVecPtr bufPtr v1Word0 dq cap extraStack curBs rb r0 Frame post :=
    v1_arm_ek_sent_ct1_recv_7b8_ok (block := block) (post := post)
      env selfPtr outVecPtr bufPtr v1Word0 dq c cap extraStack curBs rb r0 Frame
  no_header_recv c selfPtr outVecPtr bufPtr v1Word0 dq cap extraStack curBs rb r0 Frame post :=
    v1_arm_no_header_recv_b20_ok (block := block) (post := post)
      env selfPtr outVecPtr bufPtr v1Word0 dq c cap extraStack curBs rb r0 Frame
  header_recv c selfPtr outVecPtr bufPtr v1Word0 dq cap extraStack curBs rb r0 Frame post :=
    v1_arm_header_recv_b5c_ok (block := block) (post := post)
      env selfPtr outVecPtr bufPtr v1Word0 dq c cap extraStack curBs rb r0 Frame
  ct1_sampled c selfPtr outVecPtr bufPtr v1Word0 dq cap extraStack curBs rb r0 Frame post :=
    v1_arm_ct1_sampled_a3c_ok (block := block) (post := post)
      env selfPtr outVecPtr bufPtr v1Word0 dq c cap extraStack curBs rb r0 Frame
  ek_recv_ct1_sampled c selfPtr outVecPtr bufPtr v1Word0 dq cap extraStack curBs rb r0 Frame post :=
    v1_arm_ek_recv_ct1_sampled_bfc_ok (block := block) (post := post)
      env selfPtr outVecPtr bufPtr v1Word0 dq c cap extraStack curBs rb r0 Frame
  ct1_ack c selfPtr outVecPtr bufPtr v1Word0 dq cap extraStack curBs rb r0 Frame post :=
    v1_arm_ct1_ack_81c_ok (block := block) (post := post)
      env selfPtr outVecPtr bufPtr v1Word0 dq c cap extraStack curBs rb r0 Frame
  ct2_sampled c selfPtr outVecPtr bufPtr v1Word0 dq cap extraStack curBs rb r0 Frame post :=
    v1_arm_ct2_sampled_bc0_ok (block := block) (post := post)
      env selfPtr outVecPtr bufPtr v1Word0 dq c cap extraStack curBs rb r0 Frame

/-- Complete Stage 3 `V1State` encoder (`+0x6cc..+0x710`) inside `PqRatchetState::encode_to_vec`. -/
theorem state_v1_6cc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    {block : BitVec 64 → Nat → SepProp}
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
        V1StatePBOwn block (selfPtr + 0x80#64) dq v ∗ rest) post :=
  state_v1_of_arms_6cc_ok env (mk_v1_arms_bundle env block)
    selfPtr outVecPtr dq cap v bufPtr innerWord0 curBs rb r6cc rest post
    hsp hsp_bound hself_al hself_bnd hvf hfit_eq hcap62 hw0 hs6 hx20 hx21 hx27 hx28 hj

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateV1
