/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagTree -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagFastSha -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealDh -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.RealPrims.CryptoEval -- proof-setup: allow-public-import

/-!
# Real-Primitive Receive-DAG Node Certificate Definitions

Defines `dagOpBytesOkReal`, `dagNodeOkReal`, and `fastTreeNodeOkReal` checking each `DagOp` node
against real SHA-256/HMAC (`hmacSha256Fast`), certified real AES-256-CBC (`lookupRealDagAes`),
certified real RFC 7748 X25519 (`lookupRealDagDhPk`, `lookupRealDagDh`), and real ML-KEM-1024 /
Kyber-1024 row `0` (`compKyberPk`, `compKyberE0`, `compKyberCt0`, `compKyberSs0`).
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs

open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (canonicalVariation)
open DY.Libsignal.Composed.Refinement (trWireBytes)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberE0 compKyberPk compKyberSs0)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (hmacSha256Fast)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagDefs (DagOp)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagFastSha
  (bytesEq bytesEq_eq_beq checkSuffixNot0100 checkSuffixNot0100_eq)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDh
  (lookupRealDagAes lookupRealDagDh lookupRealDagDhPk)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagTree (BinTree btGet)

public section

set_option autoImplicit false

/-- Concrete byte evaluation check for a single `DagOp` node `id` under real primitives. -/
@[expose] def dagOpBytesOkReal (bytesOf : Nat → HwBytes) (id : Nat) (op : DagOp) : Bool :=
  let v := bytesOf id
  match op with
  | .rand _ sz => decide (sz ≠ 0)
  | .lit bs => v == bs
  | .concat l r => v == bytesOf l ++ bytesOf r
  | .dhPk s => lookupRealDagDhPk (bytesOf s) == some v
  | .dh pk sk => lookupRealDagDh (bytesOf sk) (bytesOf pk) == some v
  | .kdf a b => v == hmacSha256Fast (bytesOf a) (bytesOf b)
  | .symEncPt k iv _ ptBs => lookupRealDagAes (bytesOf k) (bytesOf iv) ptBs == some v
  | .trunc8 a => v == (bytesOf a).take 8
  | .trWire ver rk cnt prev ct pq addr =>
      v == trWireBytes addr canonicalVariation
        { version := ver.toNat, ratchetKey := bytesOf rk, counter := cnt.toNat,
          previousCounter := prev.toNat, ciphertext := bytesOf ct } (bytesOf pq)
  | .kemEncap p e =>
      bytesOf p == compKyberPk && bytesOf e == compKyberE0 && v == compKyberCt0
  | .kemSS p e =>
      bytesOf p == compKyberPk && bytesOf e == compKyberE0 && v == compKyberSs0

/-- Full per-node real-primitive certificate: topological order, byte evaluation, `< 2048` length,
and for `isAI = true`, length `≥ 8` and non-matching `[0x01, 0x00]` anchor suffix. -/
@[expose] def dagNodeOkReal (opOf : Nat → DagOp) (bytesOf : Nat → HwBytes) (id : Nat) : Bool :=
  let op := opOf id
  let v := bytesOf id
  op.childrenLt id &&
  decide (v.length < 2048) &&
  dagOpBytesOkReal bytesOf id op &&
  (!op.isAI || (decide (8 ≤ v.length) &&
    !(decide (38 ≤ v.length) && (v.drop (v.length - 2) == [0x01#8, 0x00#8]))))

@[expose] def fastOpBytesOkReal (bytesOf : Nat → HwBytes) (op : DagOp) (v : HwBytes) : Bool :=
  match op with
  | .rand _ sz => !Nat.beq sz 0
  | .lit bs => bytesEq v bs
  | .concat l r => bytesEq v (bytesOf l ++ bytesOf r)
  | .dhPk s =>
      match lookupRealDagDhPk (bytesOf s) with
      | some out => bytesEq out v
      | none => false
  | .dh pk sk =>
      match lookupRealDagDh (bytesOf sk) (bytesOf pk) with
      | some out => bytesEq out v
      | none => false
  | .kdf a b => bytesEq v (hmacSha256Fast (bytesOf a) (bytesOf b))
  | .symEncPt k iv _ ptBs =>
      match lookupRealDagAes (bytesOf k) (bytesOf iv) ptBs with
      | some out => bytesEq out v
      | none => false
  | .trunc8 a => bytesEq v ((bytesOf a).take 8)
  | .trWire ver rk cnt prev ct pq addr =>
      bytesEq v (trWireBytes addr canonicalVariation
        { version := ver.toNat, ratchetKey := bytesOf rk, counter := cnt.toNat,
          previousCounter := prev.toNat, ciphertext := bytesOf ct } (bytesOf pq))
  | .kemEncap p e =>
      bytesEq (bytesOf p) compKyberPk && bytesEq (bytesOf e) compKyberE0 && bytesEq v compKyberCt0
  | .kemSS p e =>
      bytesEq (bytesOf p) compKyberPk && bytesEq (bytesOf e) compKyberE0 && bytesEq v compKyberSs0

@[expose] def fastTreeNodeOkReal (tree : BinTree (DagOp × HwBytes)) (bytesOf : Nat → HwBytes)
    (id : Nat) : Bool :=
  match btGet 13 tree id with
  | none => false
  | some (op, v) =>
    let len := v.length
    op.childrenLt id &&
    Nat.blt len 2048 &&
    fastOpBytesOkReal bytesOf op v &&
    (!op.isAI || (Nat.ble 8 len && checkSuffixNot0100 len v))

private theorem fastOpBytesOkReal_eq {bytesOf : Nat → HwBytes} {id : Nat} {op : DagOp} {v : HwBytes}
    (hv : bytesOf id = v) :
    fastOpBytesOkReal bytesOf op v = dagOpBytesOkReal bytesOf id op := by
  subst hv
  cases op with
  | rand ts sz => cases sz <;> rfl
  | lit bs => exact bytesEq_eq_beq _ _
  | concat l r => exact bytesEq_eq_beq _ _
  | dhPk s =>
    dsimp only [fastOpBytesOkReal, dagOpBytesOkReal]
    cases lookupRealDagDhPk (bytesOf s) with
    | none => rfl
    | some out =>
      dsimp only
      rw [bytesEq_eq_beq]
      apply Bool.eq_iff_iff.mpr
      simp [beq_iff_eq]
  | dh pk sk =>
    dsimp only [fastOpBytesOkReal, dagOpBytesOkReal]
    cases lookupRealDagDh (bytesOf sk) (bytesOf pk) with
    | none => rfl
    | some out =>
      dsimp only
      rw [bytesEq_eq_beq]
      apply Bool.eq_iff_iff.mpr
      simp [beq_iff_eq]
  | kdf a b => exact bytesEq_eq_beq _ _
  | symEncPt k iv ptTs ptBs =>
    dsimp only [fastOpBytesOkReal, dagOpBytesOkReal]
    cases lookupRealDagAes (bytesOf k) (bytesOf iv) ptBs with
    | none => rfl
    | some out =>
      dsimp only
      rw [bytesEq_eq_beq]
      apply Bool.eq_iff_iff.mpr
      simp [beq_iff_eq]
  | trunc8 a => exact bytesEq_eq_beq _ _
  | trWire ver rk cnt prev ct pq addr =>
    dsimp only [fastOpBytesOkReal, dagOpBytesOkReal]
    rw [bytesEq_eq_beq]
  | kemEncap p e =>
    dsimp only [fastOpBytesOkReal, dagOpBytesOkReal]
    rw [bytesEq_eq_beq, bytesEq_eq_beq, bytesEq_eq_beq]
  | kemSS p e =>
    dsimp only [fastOpBytesOkReal, dagOpBytesOkReal]
    rw [bytesEq_eq_beq, bytesEq_eq_beq, bytesEq_eq_beq]

theorem fastTreeNodeOkReal_sound {tree : BinTree (DagOp × HwBytes)} {opOf : Nat → DagOp}
    {bytesOf : Nat → HwBytes} {id : Nat}
    (hop : ∀ p, btGet 13 tree id = some p → opOf id = p.1)
    (hbs : ∀ p, btGet 13 tree id = some p → bytesOf id = p.2)
    (hok : fastTreeNodeOkReal tree bytesOf id = true) :
    dagNodeOkReal opOf bytesOf id = true := by
  unfold fastTreeNodeOkReal at hok
  cases hget : btGet 13 tree id with
  | none => rw [hget] at hok; contradiction
  | some p =>
    rcases p with ⟨op, v⟩
    rw [hget] at hok
    dsimp only at hok
    have hop' : opOf id = op := hop (op, v) hget
    have hbs' : bytesOf id = v := hbs (op, v) hget
    have hblt : Nat.blt v.length 2048 = decide (v.length < 2048) := by
      apply Bool.eq_iff_iff.mpr; simp [Nat.blt, Nat.ble_eq]
    have hble : Nat.ble 8 v.length = decide (8 ≤ v.length) := by
      apply Bool.eq_iff_iff.mpr; simp [Nat.ble_eq]
    rw [hblt, hble, checkSuffixNot0100_eq v, fastOpBytesOkReal_eq hbs'] at hok
    unfold dagNodeOkReal
    simpa [hop', hbs'] using hok

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs
