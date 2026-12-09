/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTrials
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoSetup
import DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.Basic

/-!
# Certified DAG Walk: `DagOp` Predicates and DH Normalization Lemmas

Defines boolean `DagOp` matchers (`isRandOp`, `isDhPkOp`, `isDhOp`, `isKemEncapOp`, `isKemSSOp`,
`checkDhRand`, `isSymEncPtOp`, `isTrWireOp`) and symbolic X25519 `dhPk` normalization helpers
(`norm_dhPk`, `agree_dhPk`, `createChain_dhPk`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk0

open scoped DY.Libsignal.Composed
attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instBytesLength_symbolic
  DY.Libsignal.Composed.instAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instExecTraceTypes_symbolic
  DY.Libsignal.Composed.instBaseAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecEntryT
  DY.Libsignal.Composed.instHasExecEntryTBaseAttackerKnowledge
  DY.Libsignal.Composed.instHasExecTrace
  DY.Libsignal.Composed.instHasSubF
  DY.Libsignal.Composed.instHasSubFAttackerKnowledge
  DY.Libsignal.Composed.instHasSubFLength

open DY (Bytes)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (agree)
open DY.Libsignal.TripleRatchet (createChain kdfRk)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagDefs (DagOp)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagData (dagSize dagOp)

def isRandOp (op : DagOp) (ts len : Nat) : Bool :=
  match op with | .rand t l => decide (t = ts) && decide (l = len) | _ => false

def isDhPkOp (op : DagOp) (s : Nat) : Bool :=
  match op with | .dhPk x => decide (x = s) | _ => false

def isDhOp (op : DagOp) (a b : Nat) : Bool :=
  match op with | .dh x y => decide (x = a) && decide (y = b) | _ => false

def isKemEncapOp (op : DagOp) (pk ent : Nat) : Bool :=
  match op with | .kemEncap p e => decide (p = pk) && decide (e = ent) | _ => false

def isKemSSOp (op : DagOp) (pk ent : Nat) : Bool :=
  match op with | .kemSS p e => decide (p = pk) && decide (e = ent) | _ => false

def checkDhRand (s1 pk1 s2 pk2 id ts1 ts2 : Nat) : Bool :=
  decide (id < dagSize) && decide (s1 < dagSize) && decide (s2 < dagSize) &&
  isDhOp (dagOp id) pk1 s2 &&
  isDhPkOp (dagOp pk1) s1 &&
  isDhPkOp (dagOp pk2) s2 &&
  isRandOp (dagOp s1) ts1 32 &&
  isRandOp (dagOp s2) ts2 32

def isSymEncPtOp (op : DagOp) (ck iv ptTs : Nat) (pt : HwBytes) : Bool :=
  match op with
  | .symEncPt c i t p => decide (c = ck) && decide (i = iv) && decide (t = ptTs) && decide (p = pt)
  | _ => false

def isTrWireOp (op : DagOp) (ver : UInt8) (rk : Nat) (cnt prev : UInt32)
    (ct pq : Nat) (addr : HwBytes) : Bool :=
  match op with
  | .trWire v r c p ct' pq' ad =>
    decide (v = ver) && decide (r = rk) && decide (c = cnt) && decide (p = prev) &&
    decide (ct' = ct) && decide (pq' = pq) && decide (ad = addr)
  | _ => false

theorem norm_dhPk (a : Bytes) :
    DY.X25519.normalizeX25519Key (dhPk a) = dhPk a := by
  dsimp only [DY.X25519.normalizeX25519Key, DY.DiffieHellman.dhPk,
    DY.DiffieHellman.instCanDHBytes]
  rw [DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF]

theorem agree_dhPk (pkSk sk : Bytes) :
    agree (dhPk pkSk) sk = DY.DiffieHellman.dh (dhPk pkSk) sk := by
  unfold agree; rw [norm_dhPk]

theorem createChain_dhPk (rk pkSk sk : Bytes) :
    createChain rk (dhPk pkSk) sk = kdfRk rk (DY.DiffieHellman.dh (dhPk pkSk) sk) := by
  unfold createChain DY.X25519.agree; rw [norm_dhPk]

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk0
