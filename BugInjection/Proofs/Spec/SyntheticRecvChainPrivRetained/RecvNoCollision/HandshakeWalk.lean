/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.DefsI0
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.DagDefs
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData
public import BugInjection.Proofs.Spec.Common443.CompSetupSecrecy
import DyLeanLemmas.DY.Bytes.Basic
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDefs
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue

/-!
# Setup Normalization and Shared DAG-Op Predicates (`HandshakeWalk.lean`)
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.HandshakeWalk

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

open DY (Bytes ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (PQXDHState agree)
open DY.Libsignal.TripleRatchet (litByte createChain kdfRk)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup setupTrace setupSecret storedStates availableStates)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (ikA ikB spkB pqskB t4)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue (bool_serialize_singleton_head)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0
  (rcprSetup rcprI0 rcprHooks0 rcprRecordsI0 rcprCompFitsPinned)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.DagDefs (DagOp)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData
  (dagSize dagOp)

abbrev r0 : ProtocolSetup := rcprRecordsI0 rcprSetup

theorem setupTrace_r0_eq_t4 : setupTrace r0 = t4 := by
  have h : setupTrace r0 = setupTrace Symbolic.Proofs.Tests.CliNonvacuity.SessionDefs.r0 := rfl
  rw [h]
  exact Symbolic.Proofs.Tests.CliNonvacuity.SessionDefs.setupTrace_r0_eq

theorem setupSecret_r0_4 : setupSecret r0 4 = pqskB :=
  Symbolic.BugInjection.Proofs.Common443.CompSetupSecrecy.setupSecret_4 (r := r0) (by decide)

def isKdfOp (op : DagOp) (a b : Nat) : Bool :=
  match op with | .kdf x y => decide (x = a) && decide (y = b) | _ => false

def isConcatOp (op : DagOp) (l r : Nat) : Bool :=
  match op with | .concat x y => decide (x = l) && decide (y = r) | _ => false

def isTrunc8Op (op : DagOp) (a : Nat) : Bool :=
  match op with | .trunc8 x => decide (x = a) | _ => false

def isLitOp (op : DagOp) (v : HwBytes) : Bool :=
  match op with | .lit x => decide (x = v) | _ => false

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

theorem kdf_of_isKdfOp {op : DagOp} {a b : Nat} (h : isKdfOp op a b = true) :
    op = .kdf a b := by
  cases op <;> simp [isKdfOp] at h; obtain ⟨rfl, rfl⟩ := h; rfl

theorem concat_of_isConcatOp {op : DagOp} {l r : Nat} (h : isConcatOp op l r = true) :
    op = .concat l r := by
  cases op <;> simp [isConcatOp] at h; obtain ⟨rfl, rfl⟩ := h; rfl

theorem trunc8_of_isTrunc8Op {op : DagOp} {a : Nat} (h : isTrunc8Op op a = true) :
    op = .trunc8 a := by
  cases op <;> simp [isTrunc8Op] at h; subst h; rfl

theorem lit_of_isLitOp {op : DagOp} {v : HwBytes} (h : isLitOp op v = true) :
    op = .lit v := by
  cases op <;> simp [isLitOp] at h; subst h; rfl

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
  unfold createChain; rw [agree_dhPk]

theorem bool_ser_false :
    (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize false =
      [litByte 0] := by
  obtain ⟨ba, _, rfl, heq⟩ := bool_serialize_singleton_head false
  exact heq

theorem bool_ser_true :
    (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize true =
      [litByte 1] := by
  obtain ⟨ba, _, rfl, heq⟩ := bool_serialize_singleton_head true
  exact heq

def pqSecretsList : List Bytes :=
  [DY.Comparse.serialize (⟨"alice", { kind := .identity, sk := ikA }⟩ :
      DY.PersistentLocalState.LocalState PQXDHState),
   DY.Comparse.serialize (⟨"bob", { kind := .identity, sk := ikB }⟩ :
      DY.PersistentLocalState.LocalState PQXDHState),
   DY.Comparse.serialize (⟨"bob", { kind := .signedPrekey, sk := spkB }⟩ :
      DY.PersistentLocalState.LocalState PQXDHState),
   DY.Comparse.serialize (⟨"bob", { kind := .pqPrekey, sk := pqskB }⟩ :
      DY.PersistentLocalState.LocalState PQXDHState)]

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.HandshakeWalk
