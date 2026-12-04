/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
import Symbolic.Proofs.Swarm.SHARED.SpqrX.Prost.MessageMerge.AppendX
import Symbolic.Proofs.Swarm.SHARED.StateSizePure
import Symbolic.Proofs.Swarm.TRREF.GrowthRecv.HelpersA

public section

set_option autoImplicit false

namespace Symbolic.Swarm.TRREF.GrowthRecvPureB

open CryptoVerification
open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.LibsignalTripleRatchet
open CryptoVerification.SpqrV1.Top.StateSize.SymP3
open CryptoVerification.SpqrV1.ProtoRepr
open CryptoVerification.SpqrV1.Prost.MessageMerge CryptoVerification.SpqrV1.Prost.MessageMerge.SymP3

theorem decodeVarintAux_length_lt :
    ∀ (fuel idx : Nat) (acc : BitVec 64) (bs rest : Bytes) (v : BitVec 64),
      Proto.decodeVarintAux fuel idx acc bs = .ok (v, rest) →
      rest.length + 1 ≤ bs.length :=
  Symbolic.Swarm.TRREF.GrowthRecv.decodeVarintAux_length_lt

theorem decodeVarint_length_lt {bs rest : Bytes} {v : BitVec 64}
    (h : Proto.decodeVarint bs = .ok (v, rest)) :
    rest.length + 1 ≤ bs.length :=
  Symbolic.Swarm.TRREF.GrowthRecv.decodeVarint_length_lt h

theorem decodeKey_length_lt {bs rest : Bytes} {tag : BitVec 32} {wt : Proto.WireType}
    (h : Proto.decodeKey bs = .ok ((tag, wt), rest)) :
    rest.length + 1 ≤ bs.length :=
  Symbolic.Swarm.TRREF.GrowthRecv.decodeKey_length_lt h

theorem takeExact_eq_ok :
    ∀ (n : Nat) (bs sub after : Bytes),
      Proto.takeExact n bs = .ok (sub, after) →
      bs = sub ++ after ∧ sub.length = n :=
  Symbolic.Swarm.TRREF.GrowthRecv.takeExact_eq_ok

theorem takeExact_length_eq {n : Nat} {bs sub after : Bytes}
    (h : Proto.takeExact n bs = .ok (sub, after)) :
    sub.length = n ∧ sub.length + after.length = bs.length :=
  Symbolic.Swarm.TRREF.GrowthRecv.takeExact_length_eq h

theorem dropExact_length_le :
    ∀ (n : Nat) (bs after : Bytes),
      Proto.dropExact n bs = .ok after →
      after.length + n = bs.length :=
  Symbolic.Swarm.TRREF.GrowthRecv.dropExact_length_le

theorem skipFieldNonGroup_length_le {wt : Proto.WireType} {bs after : Bytes}
    (h : Proto.skipFieldNonGroup wt bs = .ok after) :
    after.length ≤ bs.length :=
  Symbolic.Swarm.TRREF.GrowthRecv.skipFieldNonGroup_length_le h

theorem skipGroupLoop_length_le
    (skipInner : Proto.WireType → BitVec 32 → Bytes → Except Proto.DecodeErr Bytes)
    (hInner : ∀ wt tag bs after, skipInner wt tag bs = .ok after → after.length ≤ bs.length) :
    ∀ (fuel : Nat) (groupTag : BitVec 32) (bs after : Bytes),
      Proto.skipGroupLoop skipInner fuel groupTag bs = .ok after →
      after.length ≤ bs.length :=
  Symbolic.Swarm.TRREF.GrowthRecv.skipGroupLoop_length_le skipInner hInner

theorem skipFieldAux_length_le :
    ∀ (depth : Nat) (wt : Proto.WireType) (tag : BitVec 32) (bs after : Bytes),
      Proto.skipFieldAux depth wt tag bs = .ok after →
      after.length ≤ bs.length :=
  Symbolic.Swarm.TRREF.GrowthRecv.skipFieldAux_length_le

theorem skipField_length_le {wt : Proto.WireType} {tag : BitVec 32} {bs after : Bytes} {depth : Nat}
    (h : Proto.skipField wt tag bs depth = .ok after) :
    after.length ≤ bs.length :=
  Symbolic.Swarm.TRREF.GrowthRecv.skipField_length_le h

theorem mergeUint32_length_lt {wt : Proto.WireType} {bs rest : Bytes} {v : BitVec 32}
    (h : Proto.mergeUint32 wt bs = .ok (v, rest)) :
    rest.length + 1 ≤ bs.length :=
  Symbolic.Swarm.TRREF.GrowthRecv.mergeUint32_length_lt h

theorem mergeUint64_length_lt {wt : Proto.WireType} {bs rest : Bytes} {v : BitVec 64}
    (h : Proto.mergeUint64 wt bs = .ok (v, rest)) :
    rest.length + 1 ≤ bs.length :=
  Symbolic.Swarm.TRREF.GrowthRecv.mergeUint64_length_lt h

theorem mergeInt32_length_lt {wt : Proto.WireType} {bs rest : Bytes} {v : BitVec 32}
    (h : Proto.mergeInt32 wt bs = .ok (v, rest)) :
    rest.length + 1 ≤ bs.length :=
  Symbolic.Swarm.TRREF.GrowthRecv.mergeInt32_length_lt h

theorem mergeBool_length_lt {wt : Proto.WireType} {bs rest : Bytes} {v : Bool}
    (h : Proto.mergeBool wt bs = .ok (v, rest)) :
    rest.length + 1 ≤ bs.length :=
  Symbolic.Swarm.TRREF.GrowthRecv.mergeBool_length_lt h

theorem mergeBytes_length_le {wt : Proto.WireType} {bs rest v : Bytes}
    (h : Proto.mergeBytes wt bs = .ok (v, rest)) :
    v.length + 1 + rest.length ≤ bs.length ∧ v.length < 2 ^ 64 :=
  Symbolic.Swarm.TRREF.GrowthRecv.mergeBytes_length_le h

theorem except_bind_eq_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β}
    (h : (m >>= f) = Except.ok b) : ∃ a, m = Except.ok a ∧ f a = Except.ok b := by
  cases m with
  | error _ => contradiction
  | ok a => exact ⟨a, rfl, h⟩

theorem keyAdvanceLoop_ooo_length_le (hkdf : HkdfFn) (ed : ChainEpochDirection)
    (atIdx : BitVec 32) (params : ChainParamsPB) {ed' : ChainEpochDirection}
    (h : ed.keyAdvanceLoop hkdf atIdx params = .ok ed') :
    ed'.next.length ≤ max ed.next.length 32 ∧
      ed'.prev.data.length ≤ ed.prev.data.length + 36 * (params.maxOooKeysOrDefault.toNat + 1) :=
  Symbolic.Swarm.TRREF.GrowthRecv.keyAdvanceLoop_ooo_length_le hkdf ed atIdx params h

theorem key_ooo_encodeRaw_le (hkdf : HkdfFn) (ed : ChainEpochDirection)
    (atIdx : BitVec 32) (params : ChainParamsPB) {ed' : ChainEpochDirection} {out : Bytes}
    (hooo : params.maxOooKeysOrDefault.toNat ≤ 2000)
    (h : ed.key hkdf atIdx params = .ok (ed', out)) :
    (EpochDirectionPB.encodeRaw ed'.intoPb).length ≤
      (EpochDirectionPB.encodeRaw ed.intoPb).length + 72112 :=
  Symbolic.Swarm.TRREF.GrowthRecv.key_ooo_encodeRaw_le hkdf ed atIdx params hooo h

theorem encodeVarintAux_mono :
    ∀ (fuel : Nat) {u v : BitVec 64}, u ≤ v →
      (Proto.encodeVarintAux fuel u).length ≤ (Proto.encodeVarintAux fuel v).length :=
  Symbolic.Swarm.TRREF.GrowthRecv.encodeVarintAux_mono

theorem encodeVarint_mono {u v : BitVec 64} (huv : u ≤ v) :
    (Proto.encodeVarint u).length ≤ (Proto.encodeVarint v).length :=
  Symbolic.Swarm.TRREF.GrowthRecv.encodeVarint_mono huv

theorem encodeVarintAux_length_le_of_shift :
    ∀ (fuel k : Nat) (v : BitVec 64),
      fuel ≤ 10 → k ≤ fuel → v >>> (7 * k) < 0x80#64 →
      (Proto.encodeVarintAux fuel v).length ≤ k + 1 :=
  Symbolic.Swarm.TRREF.GrowthRecv.encodeVarintAux_length_le_of_shift

theorem ushiftRight_or_eq (a c : BitVec 64) (n : Nat) :
    (a ||| c) >>> n = (a >>> n) ||| (c >>> n) := by
  ext i; simp only [BitVec.getElem_ushiftRight, BitVec.getElem_or, BitVec.getLsbD_or]

theorem varint_acc_shift_step (idx : Nat) (acc : BitVec 64) (b : BitVec 8)
    (hidx : idx < 9) (hacc : acc >>> (7 * idx) = 0#64) :
    (acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (idx * 7))) >>> (7 * idx) < 0x80#64 ∧
    (acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (idx * 7))) >>> (7 * (idx + 1)) = 0#64 := by
  have hacc2 : acc >>> (7 * (idx + 1)) = 0#64 := by
    have hsh : acc >>> (7 * (idx + 1)) = (acc >>> (7 * idx)) >>> 7 := by
      ext i; simp only [BitVec.getElem_ushiftRight, BitVec.getLsbD_ushiftRight]; congr 1; omega
    rw [hsh, hacc]; rfl
  rw [ushiftRight_or_eq, hacc, BitVec.zero_or]
  rw [ushiftRight_or_eq, hacc2, BitVec.zero_or]
  have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨
      idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (revert b; decide)

theorem decodeVarintAux_encodeVarint_length_le :
    ∀ (fuel idx : Nat) (acc : BitVec 64) (bs rest : Bytes) (v : BitVec 64),
      idx + fuel ≤ 10 → acc >>> (7 * idx) = 0#64 →
      Proto.decodeVarintAux fuel idx acc bs = .ok (v, rest) →
      (Proto.encodeVarint v).length + rest.length ≤ idx + bs.length :=
  Symbolic.Swarm.TRREF.GrowthRecv.decodeVarintAux_encodeVarint_length_le

theorem decodeVarint_encodeVarint_length_le {bs rest : Bytes} {v : BitVec 64}
    (h : Proto.decodeVarint bs = .ok (v, rest)) :
    (Proto.encodeVarint v).length + rest.length ≤ bs.length :=
  Symbolic.Swarm.TRREF.GrowthRecv.decodeVarint_encodeVarint_length_le h

end Symbolic.Swarm.TRREF.GrowthRecvPureB
