/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.DefsI0
public import Symbolic.Proofs.Tests.CliNonvacuity.Table.Defs
public import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
public import Symbolic.Proofs.Tests.CliNonvacuity.SessionEval

/-!
# Certified Symbolic-SPQR DAG Definitions (`RecvDagDefs.lean`)

Defines the 11-constructor concrete node algebra `DagOp`, shape reconstruction `dagShape`,
and `Trie`-bucketed `O(N)` pairwise non-collision checker `dagPairwiseOk`, parametric over
all `S : OpaqueSymbolSemantics`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvDagDefs

open scoped DY.Libsignal.Composed
open DY.Libsignal (HwBytes)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm
  (tRnd tLit tCat tDhPk tDh tKdf tSym tTr8 tKemEnc tKemSS tTrW)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (emptyTrie trieBucket trieInsert foldl_memoTrie_mem forceTrieOnce forceTrieOnce_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (firstTwoBytesKey)

inductive DagOp where
  | lit (bs : HwBytes)
  | rand (ts sz : Nat)
  | concat (l r : Nat)
  | dhPk (sk : Nat)
  | dh (pk sk : Nat)
  | kdf (salt ikm : Nat)
  | trunc8 (inp : Nat)
  | symEncPt (key iv ts : Nat) (pt : HwBytes)
  | trWire (ver : UInt8) (rk : Nat) (cnt prev : UInt32) (ct pq : Nat) (addr : HwBytes)
  | kemEncap (pk ent : Nat)
  | kemSS (pk ent : Nat)
  deriving DecidableEq

def DagOp.isAI : DagOp → Bool
  | .lit _ | .concat _ _ | .trWire _ _ _ _ _ _ _ => false
  | _ => true

def trWireShapeVar (addr : HwBytes) : DY.TrWire.EncodingVariation :=
  { DY.TrWire.canonicalVariation with
    fields := .extra 6 (.bytes addr) 0 0 :: DY.TrWire.canonicalVariation.fields }

def dagShape (opOf : Nat → DagOp) (id : Nat) : DY.Bytes :=
  match opOf id with
  | .lit bs => tLit bs
  | .rand ts sz => tRnd ts sz
  | .concat l r =>
    tCat (if l < id then dagShape opOf l else tLit [])
         (if r < id then dagShape opOf r else tLit [])
  | .dhPk sk =>
    tDhPk (if sk < id then dagShape opOf sk else tLit [])
  | .dh pk sk =>
    DY.DiffieHellman.dh
      (if pk < id then dagShape opOf pk else tLit [])
      (if sk < id then dagShape opOf sk else tLit [])
  | .kdf salt ikm =>
    tKdf (if salt < id then dagShape opOf salt else tLit [])
         (if ikm < id then dagShape opOf ikm else tLit [])
  | .trunc8 inp =>
    tTr8 (if inp < id then dagShape opOf inp else tLit [])
  | .symEncPt key iv ts _ =>
    tSym (if key < id then dagShape opOf key else tLit [])
         (if iv < id then dagShape opOf iv else tLit [])
         (tRnd ts 32)
  | .trWire ver rk cnt prev ct pq addr =>
    tTrW ver
      (if rk < id then dagShape opOf rk else tLit [])
      cnt prev
      (if ct < id then dagShape opOf ct else tLit [])
      (if pq < id then dagShape opOf pq else tLit [])
      (trWireShapeVar addr)
  | .kemEncap pk ent =>
    tKemEnc (if pk < id then dagShape opOf pk else tLit [])
            (if ent < id then dagShape opOf ent else tLit [])
  | .kemSS pk ent =>
    tKemSS (if pk < id then dagShape opOf pk else tLit [])
           (if ent < id then dagShape opOf ent else tLit [])
termination_by id

def dagPairwiseOk (dagSize : Nat) (opOf : Nat → DagOp) (bOf : Nat → HwBytes) : Bool :=
  let ids := List.range dagSize
  forceTrieOnce
    (ids.foldl (fun mt i => trieInsert mt (firstTwoBytesKey (bOf i)) i) (emptyTrie 8))
    fun mt =>
      ids.all fun i =>
        (trieBucket mt (firstTwoBytesKey (bOf i))).all fun j =>
          Nat.beq i j || (!(opOf i).isAI && !(opOf j).isAI) || !(bOf i == bOf j)

theorem dagPairwiseOk_eq_of_ai {dagSize : Nat} {opOf : Nat → DagOp} {bOf : Nat → HwBytes}
    (hpw : dagPairwiseOk dagSize opOf bOf = true)
    {i j : Nat} (hi : i < dagSize) (hj : j < dagSize)
    (hai : (opOf i).isAI = true ∨ (opOf j).isAI = true)
    (hbytes : bOf i = bOf j) : i = j := by
  unfold dagPairwiseOk at hpw
  rw [forceTrieOnce_eq] at hpw
  have hkey : firstTwoBytesKey (bOf i) = firstTwoBytesKey (bOf j) := by rw [hbytes]
  have hbuck : j ∈ trieBucket
      ((List.range dagSize).foldl
        (fun mt k => trieInsert mt (firstTwoBytesKey (bOf k)) k) (emptyTrie 8))
      (firstTwoBytesKey (bOf i)) := by
    rw [hkey]
    exact foldl_memoTrie_mem (fun k => firstTwoBytesKey (bOf k)) _ (emptyTrie 8) j
      (Or.inl (List.mem_range.mpr hj))
  have hij := List.all_eq_true.mp (List.all_eq_true.mp hpw i (List.mem_range.mpr hi)) j hbuck
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne] at hij
  rcases hij with (heq | ⟨hni, hnj⟩) | hne
  · exact Nat.beq_eq.mp heq
  · rcases hai with h1 | h2 <;> simp_all
  · exact absurd hbytes hne

end Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvDagDefs
