/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
import Symbolic.Proofs.SpecLemmas.ProofHubsPure
import Symbolic.Proofs.Swarm.SHARED.SpqrX.Prost.MessageMerge.AppendX
public import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.Helpers1APure -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top -- shake: keep
import Symbolic.Proofs.Swarm.TRREF.GrowthRecv.HelpersA

public section

set_option autoImplicit false

namespace Symbolic.Swarm.TRREF.GrowthRecvPureB

open CryptoVerification
open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.LibsignalTripleRatchet
open CryptoVerification.SpqrV1.Top.StateSize CryptoVerification.SpqrV1.Top.StateSize.SymP3
open CryptoVerification.SpqrV1.ProtoRepr
open CryptoVerification.SpqrV1.Prost.MessageMerge CryptoVerification.SpqrV1.Prost.MessageMerge.SymP3

theorem encodeVarintAux_fuel_mono :
    ∀ (fuel : Nat) (v : BitVec 64),
      (Proto.encodeVarintAux fuel v).length ≤ (Proto.encodeVarintAux (fuel + 1) v).length :=
  Symbolic.Swarm.TRREF.GrowthRecv.encodeVarintAux_fuel_mono

theorem encodeVarintAux_length_pos :
    ∀ (fuel : Nat) (v : BitVec 64), 1 ≤ (Proto.encodeVarintAux fuel v).length :=
  Symbolic.Swarm.TRREF.GrowthRecv.encodeVarintAux_length_pos

theorem encodeVarintAux_subadd :
    ∀ (fuel : Nat) {w u v : BitVec 64},
      w.toNat ≤ u.toNat + v.toNat →
      (Proto.encodeVarintAux fuel w).length ≤
        (Proto.encodeVarintAux fuel u).length + (Proto.encodeVarintAux fuel v).length :=
  Symbolic.Swarm.TRREF.GrowthRecv.encodeVarintAux_subadd

theorem encodeVarint_subadd {w u v : BitVec 64} (h : w.toNat ≤ u.toNat + v.toNat) :
    (Proto.encodeVarint w).length ≤ (Proto.encodeVarint u).length + (Proto.encodeVarint v).length :=
  Symbolic.Swarm.TRREF.GrowthRecv.encodeVarint_subadd h

theorem mergeFieldsLoop_weight_le {M : Type}
    (mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (M × Bytes))
    (w : M → Nat) (depth : Nat)
    (hstep : ∀ m tag wt rest m' rest',
      mergeField m tag wt rest depth = .ok (m', rest') →
      w m' + rest'.length ≤ w m + rest.length + 1) :
    ∀ (fuel : Nat) (m m' : M) (bs : Bytes),
      Proto.mergeFieldsLoop mergeField fuel m bs depth = .ok m' →
      w m' ≤ w m + bs.length :=
  Symbolic.Swarm.TRREF.GrowthRecv.mergeFieldsLoop_weight_le mergeField w depth hstep

theorem mergeFieldsLoop_weight_le_lt64 {M : Type}
    (mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (M × Bytes))
    (w : M → Nat) (depth : Nat)
    (hstep : ∀ m tag wt rest m' rest',
      w m + rest.length < 2 ^ 64 →
      mergeField m tag wt rest depth = .ok (m', rest') →
      w m' + rest'.length ≤ w m + rest.length + 1) :
    ∀ (fuel : Nat) (m m' : M) (bs : Bytes),
      w m + bs.length < 2 ^ 64 →
      Proto.mergeFieldsLoop mergeField fuel m bs depth = .ok m' →
      w m' ≤ w m + bs.length :=
  Symbolic.Swarm.TRREF.GrowthRecv.mergeFieldsLoop_weight_le_lt64 mergeField w depth hstep

theorem mergeUint32_encodeUint32Field_length_le (tag : BitVec 32) {wt : Proto.WireType} {bs rest : Bytes} {v : BitVec 32}
    (htag : (Proto.encodeKey tag .varint).length = 1)
    (h : Proto.mergeUint32 wt bs = .ok (v, rest)) :
    (Proto.encodeUint32Field tag v).length + rest.length ≤ bs.length + 1 :=
  Symbolic.Swarm.TRREF.GrowthRecv.mergeUint32_encodeUint32Field_length_le tag htag h

theorem mergeBytes_encodeBytesField_length_le (tag : BitVec 32) {wt : Proto.WireType} {bs rest v : Bytes}
    (htag : (Proto.encodeKey tag .lengthDelimited).length = 1)
    (h : Proto.mergeBytes wt bs = .ok (v, rest)) :
    (Proto.encodeBytesField tag v).length + rest.length ≤ bs.length + 1 :=
  Symbolic.Swarm.TRREF.GrowthRecv.mergeBytes_encodeBytesField_length_le tag htag h

theorem epochDir_mergeField_length_le (depth : Nat) (m : EpochDirectionPB) (tag : BitVec 32) (wt : Proto.WireType)
    (rest : Bytes) (m' : EpochDirectionPB) (rest' : Bytes)
    (h : EpochDirectionPB.mergeField m tag wt rest depth = .ok (m', rest')) :
    (EpochDirectionPB.encodeRaw m').length + rest'.length ≤
      (EpochDirectionPB.encodeRaw m).length + rest.length + 1 :=
  Symbolic.Swarm.TRREF.GrowthRecv.epochDir_mergeField_length_le depth m tag wt rest m' rest' h

theorem mergeOptMessage_epochDir_length_le (tag : BitVec 32) (wt : Proto.WireType)
    (opt opt' : Option EpochDirectionPB) (rest rest' : Bytes) (depth : Nat)
    (htag : (Proto.encodeKey tag .lengthDelimited).length = 1)
    (hlt : (Proto.encodeOptMessage EpochDirectionPB.encodeRaw tag opt).length + rest.length < 2 ^ 64)
    (h : Proto.mergeOptMessage EpochDirectionPB.mergeField wt opt rest depth = .ok (opt', rest')) :
    (Proto.encodeOptMessage EpochDirectionPB.encodeRaw tag opt').length + rest'.length ≤
      (Proto.encodeOptMessage EpochDirectionPB.encodeRaw tag opt).length + rest.length + 1 :=
  Symbolic.Swarm.TRREF.GrowthRecv.mergeOptMessage_epochDir_length_le tag wt opt opt' rest rest' depth htag hlt h

theorem chainEpoch_mergeField_length_le (m : ChainEpochPB) (tag : BitVec 32) (wt : Proto.WireType)
    (rest : Bytes) (depth : Nat) (m' : ChainEpochPB) (rest' : Bytes)
    (hlt : (ChainEpochPB.encodeRaw m).length + rest.length < 2 ^ 64)
    (h : ChainEpochPB.mergeField m tag wt rest depth = .ok (m', rest')) :
    (ChainEpochPB.encodeRaw m').length + rest'.length ≤
      (ChainEpochPB.encodeRaw m).length + rest.length + 1 :=
  Symbolic.Swarm.TRREF.GrowthRecv.chainEpoch_mergeField_length_le m tag wt rest depth m' rest' hlt h

@[scoped simp]
theorem encodeRepeatedMessage_cons {M : Type} (encodeRaw : M → Bytes) (tag : BitVec 32)
    (m : M) (ms : List M) :
    Proto.encodeRepeatedMessage encodeRaw tag (m :: ms) =
      Proto.encodeMessage encodeRaw tag m ++ Proto.encodeRepeatedMessage encodeRaw tag ms := rfl

theorem encodeRepeatedMessage_append {M : Type} (encodeRaw : M → Bytes) (tag : BitVec 32)
    (ms : List M) (m : M) :
    Proto.encodeRepeatedMessage encodeRaw tag (ms ++ [m]) =
      Proto.encodeRepeatedMessage encodeRaw tag ms ++ Proto.encodeMessage encodeRaw tag m :=
  Symbolic.Swarm.TRREF.GrowthRecv.encodeRepeatedMessage_append encodeRaw tag ms m

theorem mergeRepeatedMessage_chainEpoch_length_le (wt : Proto.WireType)
    (ms ms' : List ChainEpochPB) (rest rest' : Bytes) (depth : Nat)
    (h : Proto.mergeRepeatedMessage ChainEpochPB.mergeField wt ms rest depth = .ok (ms', rest')) :
    (Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ms').length + rest'.length ≤
      (Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ms).length + rest.length + 1 :=
  Symbolic.Swarm.TRREF.GrowthRecv.mergeRepeatedMessage_chainEpoch_length_le wt ms ms' rest rest' depth h

@[expose] def optWeight {M : Type} (w : M → Nat) : Option M → Nat
  | none => 0
  | some m => w m

@[scoped simp] theorem optWeight_none {M : Type} (w : M → Nat) : optWeight w none = 0 := rfl
@[scoped simp] theorem optWeight_some {M : Type} (w : M → Nat) (m : M) : optWeight w (some m) = w m := rfl

theorem mergeOptMessage_weight_le {M : Type} [Inhabited M]
    (mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (M × Bytes))
    (w : M → Nat) (hdef : w default = 0) (depth : Nat)
    (hstep : ∀ d m tag wt rest m' rest',
      mergeField m tag wt rest d = .ok (m', rest') →
      w m' + rest'.length ≤ w m + rest.length + 1)
    (wt : Proto.WireType) (opt opt' : Option M) (bs after : Bytes)
    (h : Proto.mergeOptMessage mergeField wt opt bs depth = .ok (opt', after)) :
    optWeight w opt' + after.length ≤ optWeight w opt + bs.length :=
  Symbolic.Swarm.TRREF.GrowthRecv.mergeOptMessage_weight_le mergeField w hdef depth hstep wt opt opt' bs after h

theorem mergeOptMessage_rest_length_le {M : Type} [Inhabited M]
    (mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (M × Bytes))
    (wt : Proto.WireType) (opt opt' : Option M) (bs after : Bytes) (depth : Nat)
    (h : Proto.mergeOptMessage mergeField wt opt bs depth = .ok (opt', after)) :
    after.length + 1 ≤ bs.length :=
  Symbolic.Swarm.TRREF.GrowthRecv.mergeOptMessage_rest_length_le mergeField wt opt opt' bs after depth h

abbrev linkToPb (link : ChainEpoch) : ChainEpochPB :=
  { send := some link.send.intoPb, recv := some link.recv.intoPb }

@[expose] def chainWeight (c : ChainPB) : Nat :=
  (Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 c.links).length + c.nextRoot.length

@[expose] def optChainWeight : Option ChainPB → Nat := optWeight chainWeight

theorem chainPB_mergeField_weight_le (d : Nat) (m : ChainPB) (tag : BitVec 32) (wt : Proto.WireType)
    (rest : Bytes) (m' : ChainPB) (rest' : Bytes)
    (h : ChainPB.mergeField m tag wt rest d = .ok (m', rest')) :
    chainWeight m' + rest'.length ≤ chainWeight m + rest.length + 1 :=
  Symbolic.Swarm.TRREF.GrowthRecv.chainPB_mergeField_weight_le d m tag wt rest m' rest' h

@[expose] def vnWeight (v : VersionNegotiationPB) : Nat := v.authKey.length

@[expose] def optVnWeight : Option VersionNegotiationPB → Nat := optWeight vnWeight

theorem vnPB_mergeField_weight_le (d : Nat) (m : VersionNegotiationPB) (tag : BitVec 32) (wt : Proto.WireType)
    (rest : Bytes) (m' : VersionNegotiationPB) (rest' : Bytes)
    (h : VersionNegotiationPB.mergeField m tag wt rest d = .ok (m', rest')) :
    vnWeight m' + rest'.length ≤ vnWeight m + rest.length + 1 :=
  Symbolic.Swarm.TRREF.GrowthRecv.vnPB_mergeField_weight_le d m tag wt rest m' rest' h

theorem chainParamsPB_encodeOptMessage_length_le (tag : BitVec 32) (opt : Option ChainParamsPB) :
    (Proto.encodeOptMessage ChainParamsPB.encodeRaw tag opt).length ≤ 66 :=
  Symbolic.Swarm.TRREF.GrowthRecv.chainParamsPB_encodeOptMessage_length_le tag opt

theorem vnPB_encodeOptMessage_length_le (opt : Option VersionNegotiationPB) :
    (Proto.encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 opt).length ≤ optVnWeight opt + 154 :=
  Symbolic.Swarm.TRREF.GrowthRecv.vnPB_encodeOptMessage_length_le opt

theorem chainPB_encodeOptMessage_length_le (c : ChainPB) :
    (Proto.encodeOptMessage ChainPB.encodeRaw 2#32 (some c)).length ≤ chainWeight c + 176 :=
  Symbolic.Swarm.TRREF.GrowthRecv.chainPB_encodeOptMessage_length_le c

end Symbolic.Swarm.TRREF.GrowthRecvPureB
