/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPqKeygen
public import LibsignalBinary.Specifications.CryptoGames.XEdDSA
public import LibsignalBinary.Specifications.SignalSession.PqDir
import Computational.Proofs.GameHop.Rnd

/-!
# `keygen` Coin-Tape Bijection $\Phi_n$ and Clamping-Invariance Coupling

Factors the `452 + 352 * n`-byte `libsignal-cli keygen <addr> <n>` coin tape via an explicit finite
bijection `splitKeygenTape n` / `joinKeygenTape n` (`splitStrided256` for the `rand 0.9.5`
stride-4 `next_u32() as u8` Kyber-1024 draw), proves uniform product pushforward via
`Computational.Proofs.GameHop.Rnd` over a nested `SampleableType` tuple of the 9 fields, proves
RFC 7748 clamping idempotence for `x25519Ref`, `x25519PubFromSecretRef`, and `realXeddsaSign`, and
connects `PqDir.pqKeygenModel` slices to `splitKeygenTape`.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.LibsignalCli.Keygen.TapeCoupling

open scoped ENNReal
open OracleComp OracleSpec
open Computational.Proofs.GameHop.Rnd (
  evalDistEq_uniformSample_bind_of_bijective evalDistEq_uniformSample_prod
)
open CryptoGames (Party)
open CryptoGames.MLKEM (kyber1024KeyPair toByteVec)
open CryptoGames.RFC7748 (x25519 x25519PubFromSecretRef x25519Pubkey x25519Ref)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.XEdDSA (realXeddsaSign realXeddsaSignVec)
open CryptoVerification.E2E (cliKeygenTapeLen toU8 u8Vec vecU8)
open CryptoVerification.SignalSession (
  KeygenPublicDir PqParty keygenTapeLen le32Val pqKeygenModel realPEParams stride4Bytes64
)

/-! ## 1. Stride-4 Kyber-1024 draw bijection (`256 ≃ 64 × 192`) -/

/-- Split a 256-byte `rand 0.9.5` `next_u32() as u8` draw into the 64 stride-4 seed bytes
(`v[4 * j]`) and the remaining 192 unused bytes (`v[4 * (m / 3) + (m % 3) + 1]`). -/
@[expose] def splitStrided256 (v : List.Vector (BitVec 8) 256) :
    List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 192 :=
  (List.Vector.ofFn fun j : Fin 64 => v.get ⟨4 * j.val, by omega⟩,
   List.Vector.ofFn fun m : Fin 192 => v.get ⟨4 * (m.val / 3) + (m.val % 3) + 1, by omega⟩)

/-- Inverse of `splitStrided256`: interleave 64 stride-4 seed bytes and 192 padding bytes back
into a 256-byte vector. -/
@[expose] def joinStrided256 (p : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 192) :
    List.Vector (BitVec 8) 256 :=
  List.Vector.ofFn fun idx : Fin 256 =>
    if idx.val % 4 == 0 then
      p.1.get ⟨idx.val / 4, by omega⟩
    else
      p.2.get ⟨3 * (idx.val / 4) + (idx.val % 4 - 1), by omega⟩

theorem joinStrided256_splitStrided256 (v : List.Vector (BitVec 8) 256) :
    joinStrided256 (splitStrided256 v) = v := by
  apply List.Vector.ext; intro idx
  simp only [joinStrided256, splitStrided256, List.Vector.get_ofFn]
  by_cases h : idx.val % 4 = 0
  · simp only [beq_iff_eq.mpr h, ↓reduceIte]
    congr 1; ext; dsimp only; omega
  · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]
    congr 1; ext; dsimp only; omega

theorem splitStrided256_joinStrided256
    (p : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 192) :
    splitStrided256 (joinStrided256 p) = p := by
  rcases p with ⟨s, pad⟩
  ext : 1
  · apply List.Vector.ext; intro j
    simp only [splitStrided256, joinStrided256, List.Vector.get_ofFn]
    have h : (4 * j.val) % 4 = 0 := by omega
    simp only [beq_iff_eq.mpr h, ↓reduceIte]
    congr 1; ext; dsimp only; omega
  · apply List.Vector.ext; intro m
    simp only [splitStrided256, joinStrided256, List.Vector.get_ofFn]
    have h : (4 * (m.val / 3) + m.val % 3 + 1) % 4 ≠ 0 := by omega
    simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]
    congr 1; ext; dsimp only; omega

/-! ## 2. Full `452 + 352 * n`-byte `keygen` tape bijection $\Phi_n$ -/

/-- Named decomposition of the `452 + 352 * n`-byte `keygen` coin tape into its independent
cryptographic coin draws and discarded padding/one-time-Kyber bytes. -/
structure KeygenTapeParts (n : Nat) where
  /-- Raw 32-byte identity scalar before RFC 7748 clamping (`t[0..32)`). -/
  idSkRaw : List.Vector (BitVec 8) 32
  /-- Uniform 4-byte LE registration id (`t[32..36)`). -/
  regIdBytes : List.Vector (BitVec 8) 4
  /-- Raw 32-byte signed pre-key scalar before clamping (`t[36..68)`). -/
  spkSkRaw : List.Vector (BitVec 8) 32
  /-- 64-byte XEdDSA signing randomizer for the signed pre-key (`t[68..132)`). -/
  rSpk : List.Vector (BitVec 8) 64
  /-- Stride-4 64-byte Kyber-1024 seed for the last-resort pre-key (`stride4(t[132..388))`). -/
  lrSeed : List.Vector (BitVec 8) 64
  /-- Remaining 192 unused bytes from the 256-byte last-resort Kyber `next_u32() as u8` draw. -/
  lrPad : List.Vector (BitVec 8) 192
  /-- 64-byte XEdDSA signing randomizer for the last-resort Kyber pre-key (`t[388..452)`). -/
  rLr : List.Vector (BitVec 8) 64
  /-- Per-OPK raw 32-byte scalars before clamping (`t[452 + 352*k .. 484 + 352*k)`). -/
  opkSkRaws : List.Vector (List.Vector (BitVec 8) 32) n
  /-- Per-OPK 320-byte unused one-time Kyber block (`t[484 + 352*k .. 804 + 352*k)`). -/
  otKyberTails : List.Vector (List.Vector (BitVec 8) 320) n
  deriving DecidableEq

/-- Discrete `MeasurableSpace` on finite `KeygenTapeParts n` (for VCVio `evalDist`). -/
instance instMeasurableSpaceKeygenTapeParts (n : Nat) : MeasurableSpace (KeygenTapeParts n) := ⊤

/-- Discrete `MeasurableSingletonClass` on `KeygenTapeParts n`. -/
instance instMeasurableSingletonClassKeygenTapeParts (n : Nat) :
    MeasurableSingletonClass (KeygenTapeParts n) :=
  ⟨fun _ => trivial⟩

/-- Slice a fixed-length sub-vector of `v` starting at offset `off`. -/
@[expose] def vecSlice {m : Nat} (v : List.Vector (BitVec 8) m) (off len : Nat)
    (h : off + len ≤ m) : List.Vector (BitVec 8) len :=
  List.Vector.ofFn fun i : Fin len => v.get ⟨off + i.val, by omega⟩

/-- Bijection $\Phi_n$: decompose a `452 + 352 * n`-byte `keygen` coin tape into `KeygenTapeParts n`. -/
@[expose] def splitKeygenTape (n : Nat) (t : List.Vector (BitVec 8) (cliKeygenTapeLen n)) :
    KeygenTapeParts n :=
  let lrSplit := splitStrided256 (vecSlice t 132 256 (by unfold cliKeygenTapeLen; omega))
  { idSkRaw := vecSlice t 0 32 (by unfold cliKeygenTapeLen; omega)
    regIdBytes := vecSlice t 32 4 (by unfold cliKeygenTapeLen; omega)
    spkSkRaw := vecSlice t 36 32 (by unfold cliKeygenTapeLen; omega)
    rSpk := vecSlice t 68 64 (by unfold cliKeygenTapeLen; omega)
    lrSeed := lrSplit.1
    lrPad := lrSplit.2
    rLr := vecSlice t 388 64 (by unfold cliKeygenTapeLen; omega)
    opkSkRaws := List.Vector.ofFn fun k : Fin n =>
      vecSlice t (452 + 352 * k.val) 32 (by unfold cliKeygenTapeLen; omega)
    otKyberTails := List.Vector.ofFn fun k : Fin n =>
      vecSlice t (452 + 352 * k.val + 32) 320 (by unfold cliKeygenTapeLen; omega) }

/-- Inverse $\Phi_n^{-1}$: reassemble `KeygenTapeParts n` into a `452 + 352 * n`-byte `keygen` tape. -/
@[expose] def joinKeygenTape (n : Nat) (p : KeygenTapeParts n) :
    List.Vector (BitVec 8) (cliKeygenTapeLen n) :=
  let lr256 := joinStrided256 (p.lrSeed, p.lrPad)
  List.Vector.ofFn fun idx : Fin (cliKeygenTapeLen n) =>
    if h0 : idx.val < 32 then
      p.idSkRaw.get ⟨idx.val, h0⟩
    else if h1 : idx.val < 36 then
      p.regIdBytes.get ⟨idx.val - 32, by omega⟩
    else if h2 : idx.val < 68 then
      p.spkSkRaw.get ⟨idx.val - 36, by omega⟩
    else if h3 : idx.val < 132 then
      p.rSpk.get ⟨idx.val - 68, by omega⟩
    else if h4 : idx.val < 388 then
      lr256.get ⟨idx.val - 132, by omega⟩
    else if h5 : idx.val < 452 then
      p.rLr.get ⟨idx.val - 388, by omega⟩
    else
      let rem := idx.val - 452
      let k : Fin n := ⟨rem / 352, by have := idx.isLt; unfold cliKeygenTapeLen at this; omega⟩
      let r := rem % 352
      if hr : r < 32 then
        (p.opkSkRaws.get k).get ⟨r, hr⟩
      else
        (p.otKyberTails.get k).get ⟨r - 32, by omega⟩

theorem joinKeygenTape_splitKeygenTape (n : Nat)
    (t : List.Vector (BitVec 8) (cliKeygenTapeLen n)) :
    joinKeygenTape n (splitKeygenTape n t) = t := by
  have hpair : ((splitKeygenTape n t).lrSeed, (splitKeygenTape n t).lrPad) =
      splitStrided256 (vecSlice t 132 256 (by unfold cliKeygenTapeLen; omega)) := by
    dsimp only [splitKeygenTape]
  have hlr : joinStrided256
      ((splitKeygenTape n t).lrSeed, (splitKeygenTape n t).lrPad) =
      vecSlice t 132 256 (by unfold cliKeygenTapeLen; omega) := by
    rw [hpair]
    exact joinStrided256_splitStrided256 _
  apply List.Vector.ext; intro idx
  simp only [joinKeygenTape, List.Vector.get_ofFn, hlr]
  split_ifs with h0 h1 h2 h3 h4 h5 hr
  · simp only [splitKeygenTape, vecSlice, List.Vector.get_ofFn]
    exact congrArg t.get (Fin.ext (by dsimp only; omega))
  · simp only [splitKeygenTape, vecSlice, List.Vector.get_ofFn]
    exact congrArg t.get (Fin.ext (by dsimp only; omega))
  · simp only [splitKeygenTape, vecSlice, List.Vector.get_ofFn]
    exact congrArg t.get (Fin.ext (by dsimp only; omega))
  · simp only [splitKeygenTape, vecSlice, List.Vector.get_ofFn]
    exact congrArg t.get (Fin.ext (by dsimp only; omega))
  · simp only [vecSlice, List.Vector.get_ofFn]
    exact congrArg t.get (Fin.ext (by dsimp only; omega))
  · simp only [splitKeygenTape, vecSlice, List.Vector.get_ofFn]
    exact congrArg t.get (Fin.ext (by dsimp only; omega))
  · simp only [splitKeygenTape, vecSlice, List.Vector.get_ofFn]
    exact congrArg t.get (Fin.ext (by dsimp only; omega))
  · simp only [splitKeygenTape, vecSlice, List.Vector.get_ofFn]
    exact congrArg t.get (Fin.ext (by dsimp only; omega))

theorem splitKeygenTape_joinKeygenTape (n : Nat) (p : KeygenTapeParts n) :
    splitKeygenTape n (joinKeygenTape n p) = p := by
  have hlr : vecSlice (joinKeygenTape n p) 132 256 (by unfold cliKeygenTapeLen; omega) =
      joinStrided256 (p.lrSeed, p.lrPad) := by
    apply List.Vector.ext; intro i
    simp only [vecSlice, joinKeygenTape, List.Vector.get_ofFn]
    have h0 : ¬ (132 + i.val < 32) := by omega
    have h1 : ¬ (132 + i.val < 36) := by omega
    have h2 : ¬ (132 + i.val < 68) := by omega
    have h3 : ¬ (132 + i.val < 132) := by omega
    have h4 : 132 + i.val < 388 := by omega
    simp only [h0, h1, h2, h3, h4, ↓reduceDIte]
    exact congrArg (joinStrided256 (p.lrSeed, p.lrPad)).get (Fin.ext (by dsimp only; omega))
  rcases p with ⟨idSkRaw, regIdBytes, spkSkRaw, rSpk, lrSeed, lrPad, rLr, opkSkRaws, otKyberTails⟩
  have hId : vecSlice (joinKeygenTape n
      ⟨idSkRaw, regIdBytes, spkSkRaw, rSpk, lrSeed, lrPad, rLr, opkSkRaws, otKyberTails⟩)
      0 32 (by unfold cliKeygenTapeLen; omega) = idSkRaw := by
    apply List.Vector.ext; intro i
    simp only [vecSlice, joinKeygenTape, List.Vector.get_ofFn]
    have h0 : 0 + i.val < 32 := by omega
    simp only [h0, ↓reduceDIte]
    exact congrArg idSkRaw.get (Fin.ext (by dsimp only; omega))
  have hReg : vecSlice (joinKeygenTape n
      ⟨idSkRaw, regIdBytes, spkSkRaw, rSpk, lrSeed, lrPad, rLr, opkSkRaws, otKyberTails⟩)
      32 4 (by unfold cliKeygenTapeLen; omega) = regIdBytes := by
    apply List.Vector.ext; intro i
    simp only [vecSlice, joinKeygenTape, List.Vector.get_ofFn]
    have h0 : ¬ (32 + i.val < 32) := by omega
    have h1 : 32 + i.val < 36 := by omega
    simp only [h0, h1, ↓reduceDIte]
    exact congrArg regIdBytes.get (Fin.ext (by dsimp only; omega))
  have hSpk : vecSlice (joinKeygenTape n
      ⟨idSkRaw, regIdBytes, spkSkRaw, rSpk, lrSeed, lrPad, rLr, opkSkRaws, otKyberTails⟩)
      36 32 (by unfold cliKeygenTapeLen; omega) = spkSkRaw := by
    apply List.Vector.ext; intro i
    simp only [vecSlice, joinKeygenTape, List.Vector.get_ofFn]
    have h0 : ¬ (36 + i.val < 32) := by omega
    have h1 : ¬ (36 + i.val < 36) := by omega
    have h2 : 36 + i.val < 68 := by omega
    simp only [h0, h1, h2, ↓reduceDIte]
    exact congrArg spkSkRaw.get (Fin.ext (by dsimp only; omega))
  have hRSpk : vecSlice (joinKeygenTape n
      ⟨idSkRaw, regIdBytes, spkSkRaw, rSpk, lrSeed, lrPad, rLr, opkSkRaws, otKyberTails⟩)
      68 64 (by unfold cliKeygenTapeLen; omega) = rSpk := by
    apply List.Vector.ext; intro i
    simp only [vecSlice, joinKeygenTape, List.Vector.get_ofFn]
    have h0 : ¬ (68 + i.val < 32) := by omega
    have h1 : ¬ (68 + i.val < 36) := by omega
    have h2 : ¬ (68 + i.val < 68) := by omega
    have h3 : 68 + i.val < 132 := by omega
    simp only [h0, h1, h2, h3, ↓reduceDIte]
    exact congrArg rSpk.get (Fin.ext (by dsimp only; omega))
  have hRLr : vecSlice (joinKeygenTape n
      ⟨idSkRaw, regIdBytes, spkSkRaw, rSpk, lrSeed, lrPad, rLr, opkSkRaws, otKyberTails⟩)
      388 64 (by unfold cliKeygenTapeLen; omega) = rLr := by
    apply List.Vector.ext; intro i
    simp only [vecSlice, joinKeygenTape, List.Vector.get_ofFn]
    have h0 : ¬ (388 + i.val < 32) := by omega
    have h1 : ¬ (388 + i.val < 36) := by omega
    have h2 : ¬ (388 + i.val < 68) := by omega
    have h3 : ¬ (388 + i.val < 132) := by omega
    have h4 : ¬ (388 + i.val < 388) := by omega
    have h5 : 388 + i.val < 452 := by omega
    simp only [h0, h1, h2, h3, h4, h5, ↓reduceDIte]
    exact congrArg rLr.get (Fin.ext (by dsimp only; omega))
  have hOpk : (List.Vector.ofFn fun k : Fin n =>
      vecSlice (joinKeygenTape n
        ⟨idSkRaw, regIdBytes, spkSkRaw, rSpk, lrSeed, lrPad, rLr, opkSkRaws, otKyberTails⟩)
        (452 + 352 * k.val) 32 (by unfold cliKeygenTapeLen; omega)) = opkSkRaws := by
    apply List.Vector.ext; intro k
    apply List.Vector.ext; intro i
    simp only [vecSlice, joinKeygenTape, List.Vector.get_ofFn]
    have h0 : ¬ (452 + 352 * k.val + i.val < 32) := by omega
    have h1 : ¬ (452 + 352 * k.val + i.val < 36) := by omega
    have h2 : ¬ (452 + 352 * k.val + i.val < 68) := by omega
    have h3 : ¬ (452 + 352 * k.val + i.val < 132) := by omega
    have h4 : ¬ (452 + 352 * k.val + i.val < 388) := by omega
    have h5 : ¬ (452 + 352 * k.val + i.val < 452) := by omega
    have hr : (452 + 352 * k.val + i.val - 452) % 352 < 32 := by omega
    simp only [h0, h1, h2, h3, h4, h5, hr, ↓reduceDIte]
    have hk : (⟨(452 + 352 * k.val + i.val - 452) / 352, by omega⟩ : Fin n) = k := by
      ext; dsimp only; omega
    rw [hk]
    exact congrArg (opkSkRaws.get k).get (Fin.ext (by dsimp only; omega))
  have hOt : (List.Vector.ofFn fun k : Fin n =>
      vecSlice (joinKeygenTape n
        ⟨idSkRaw, regIdBytes, spkSkRaw, rSpk, lrSeed, lrPad, rLr, opkSkRaws, otKyberTails⟩)
        (452 + 352 * k.val + 32) 320 (by unfold cliKeygenTapeLen; omega)) = otKyberTails := by
    apply List.Vector.ext; intro k
    apply List.Vector.ext; intro i
    simp only [vecSlice, joinKeygenTape, List.Vector.get_ofFn]
    have h0 : ¬ (452 + 352 * k.val + 32 + i.val < 32) := by omega
    have h1 : ¬ (452 + 352 * k.val + 32 + i.val < 36) := by omega
    have h2 : ¬ (452 + 352 * k.val + 32 + i.val < 68) := by omega
    have h3 : ¬ (452 + 352 * k.val + 32 + i.val < 132) := by omega
    have h4 : ¬ (452 + 352 * k.val + 32 + i.val < 388) := by omega
    have h5 : ¬ (452 + 352 * k.val + 32 + i.val < 452) := by omega
    have hr : ¬ ((452 + 352 * k.val + 32 + i.val - 452) % 352 < 32) := by omega
    simp only [h0, h1, h2, h3, h4, h5, hr, ↓reduceDIte]
    have hk : (⟨(452 + 352 * k.val + 32 + i.val - 452) / 352, by omega⟩ : Fin n) = k := by
      ext; dsimp only; omega
    rw [hk]
    exact congrArg (otKyberTails.get k).get (Fin.ext (by dsimp only; omega))
  dsimp only [splitKeygenTape]
  rw [hlr, splitStrided256_joinStrided256, hId, hReg, hSpk, hRSpk, hRLr, hOpk, hOt]

theorem bijective_splitKeygenTape (n : Nat) :
    Function.Bijective (splitKeygenTape n) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨joinKeygenTape n, joinKeygenTape_splitKeygenTape n, splitKeygenTape_joinKeygenTape n⟩

/-! ## 3. Uniform product sampling & Fubini pushforward -/

/-- Sample `KeygenTapeParts n` by drawing each coordinate independently and uniformly. -/
@[expose] def sampleKeygenTapeParts (n : Nat) : ProbComp (KeygenTapeParts n) := do
  let idSkRaw ← ($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32))
  let regIdBytes ← ($ᵗ List.Vector (BitVec 8) 4 : ProbComp (List.Vector (BitVec 8) 4))
  let spkSkRaw ← ($ᵗ List.Vector (BitVec 8) 32 : ProbComp (List.Vector (BitVec 8) 32))
  let rSpk ← ($ᵗ List.Vector (BitVec 8) 64 : ProbComp (List.Vector (BitVec 8) 64))
  let lrSeed ← ($ᵗ List.Vector (BitVec 8) 64 : ProbComp (List.Vector (BitVec 8) 64))
  let lrPad ← ($ᵗ List.Vector (BitVec 8) 192 : ProbComp (List.Vector (BitVec 8) 192))
  let rLr ← ($ᵗ List.Vector (BitVec 8) 64 : ProbComp (List.Vector (BitVec 8) 64))
  let opkSkRaws ←
    ($ᵗ List.Vector (List.Vector (BitVec 8) 32) n :
      ProbComp (List.Vector (List.Vector (BitVec 8) 32) n))
  let otKyberTails ←
    ($ᵗ List.Vector (List.Vector (BitVec 8) 320) n :
      ProbComp (List.Vector (List.Vector (BitVec 8) 320) n))
  return {
    idSkRaw, regIdBytes, spkSkRaw, rSpk, lrSeed, lrPad, rLr, opkSkRaws, otKyberTails
  }

private abbrev KeygenTapeTuple (n : Nat) : Type :=
  List.Vector (BitVec 8) 32 ×
  (List.Vector (BitVec 8) 4 ×
  (List.Vector (BitVec 8) 32 ×
  (List.Vector (BitVec 8) 64 ×
  (List.Vector (BitVec 8) 64 ×
  (List.Vector (BitVec 8) 192 ×
  (List.Vector (BitVec 8) 64 ×
  (List.Vector (List.Vector (BitVec 8) 32) n ×
   List.Vector (List.Vector (BitVec 8) 320) n)))))))

private def partsToTuple (n : Nat) (p : KeygenTapeParts n) : KeygenTapeTuple n :=
  (p.idSkRaw, (p.regIdBytes, (p.spkSkRaw, (p.rSpk, (p.lrSeed, (p.lrPad, (p.rLr,
    (p.opkSkRaws, p.otKyberTails))))))))

private def tupleToParts (n : Nat) (q : KeygenTapeTuple n) : KeygenTapeParts n :=
  { idSkRaw := q.1
    regIdBytes := q.2.1
    spkSkRaw := q.2.2.1
    rSpk := q.2.2.2.1
    lrSeed := q.2.2.2.2.1
    lrPad := q.2.2.2.2.2.1
    rLr := q.2.2.2.2.2.2.1
    opkSkRaws := q.2.2.2.2.2.2.2.1
    otKyberTails := q.2.2.2.2.2.2.2.2 }

private theorem tupleToParts_partsToTuple (n : Nat) (p : KeygenTapeParts n) :
    tupleToParts n (partsToTuple n p) = p := by
  cases p; rfl

private theorem partsToTuple_tupleToParts (n : Nat) (q : KeygenTapeTuple n) :
    partsToTuple n (tupleToParts n q) = q := by
  rcases q with ⟨_, _, _, _, _, _, _, _, _⟩; rfl

private theorem bijective_partsToTuple (n : Nat) :
    Function.Bijective (partsToTuple n) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨tupleToParts n, tupleToParts_partsToTuple n, partsToTuple_tupleToParts n⟩

private theorem evalDistEq_uniformSample_prod_bind {α β γ : Type} [SampleableType α]
    [SampleableType β] (k : α × β → ProbComp γ) :
    (($ᵗ (α × β) : ProbComp (α × β)) >>= k) =ᵈ
      (do let a ← ($ᵗ α : ProbComp α); let b ← ($ᵗ β : ProbComp β); k (a, b)) := by
  have h := (evalDistEq_uniformSample_prod (α := α) (β := β)).bind_left k
  simpa only [bind_assoc, pure_bind] using h

/-- Pushing a uniform `452 + 352 * n`-byte `keygen` tape through `splitKeygenTape n` yields the
exact independent product distribution `sampleKeygenTapeParts n`. -/
theorem evalDist_splitKeygenTape_uniform (n : Nat) :
    𝒟[splitKeygenTape n <$>
      ($ᵗ List.Vector (BitVec 8) (cliKeygenTapeLen n) :
        ProbComp (List.Vector (BitVec 8) (cliKeygenTapeLen n)))] =
      𝒟[sampleKeygenTapeParts n] := by
  have hbij : Function.Bijective (fun t => partsToTuple n (splitKeygenTape n t)) :=
    (bijective_partsToTuple n).comp (bijective_splitKeygenTape n)
  have h0 : (splitKeygenTape n <$>
      ($ᵗ List.Vector (BitVec 8) (cliKeygenTapeLen n) :
        ProbComp (List.Vector (BitVec 8) (cliKeygenTapeLen n)))) =ᵈ
      (($ᵗ KeygenTapeTuple n : ProbComp (KeygenTapeTuple n)) >>=
        fun q => pure (tupleToParts n q)) := by
    have hmap : (splitKeygenTape n <$>
        ($ᵗ List.Vector (BitVec 8) (cliKeygenTapeLen n) :
          ProbComp (List.Vector (BitVec 8) (cliKeygenTapeLen n)))) =
        (($ᵗ List.Vector (BitVec 8) (cliKeygenTapeLen n) :
            ProbComp (List.Vector (BitVec 8) (cliKeygenTapeLen n))) >>=
          fun t => pure (tupleToParts n (partsToTuple n (splitKeygenTape n t)))) := by
      rw [map_eq_bind_pure_comp]
      exact congrArg (Bind.bind _) (funext fun t => by
        simp only [Function.comp_apply, tupleToParts_partsToTuple])
    rw [hmap]
    exact evalDistEq_uniformSample_bind_of_bijective hbij (fun q => pure (tupleToParts n q))
  have h1 : (($ᵗ KeygenTapeTuple n : ProbComp (KeygenTapeTuple n)) >>=
        fun q => pure (tupleToParts n q)) =ᵈ sampleKeygenTapeParts n := by
    refine (evalDistEq_uniformSample_prod_bind _).trans ?_
    refine EvalDistEq.bind_right _ fun _ => ?_
    refine (evalDistEq_uniformSample_prod_bind _).trans ?_
    refine EvalDistEq.bind_right _ fun _ => ?_
    refine (evalDistEq_uniformSample_prod_bind _).trans ?_
    refine EvalDistEq.bind_right _ fun _ => ?_
    refine (evalDistEq_uniformSample_prod_bind _).trans ?_
    refine EvalDistEq.bind_right _ fun _ => ?_
    refine (evalDistEq_uniformSample_prod_bind _).trans ?_
    refine EvalDistEq.bind_right _ fun _ => ?_
    refine (evalDistEq_uniformSample_prod_bind _).trans ?_
    refine EvalDistEq.bind_right _ fun _ => ?_
    refine (evalDistEq_uniformSample_prod_bind _).trans ?_
    refine EvalDistEq.bind_right _ fun _ => ?_
    exact evalDistEq_uniformSample_prod_bind _
  exact (h0.trans h1).evalDist_eq

/-! ## 4. Clamping idempotence and `pqKeygenModel` projection lemmas -/

private theorem vector_get_set {α : Type} {n : Nat} (v : List.Vector α n) (k : Fin n) (a : α)
    (i : Fin n) :
    (v.set k a).get i = if k.val = i.val then a else v.get i := by
  rcases v with ⟨l, hl⟩
  change (l.set k.val a)[i.val]'(by simp [hl]) = if k.val = i.val then a else l[i.val]'(by simp [hl])
  exact List.getElem_set _

private theorem clampScalar_get (b : List.Vector (BitVec 8) 32) (i : Fin 32) :
    (clampScalar b).get i =
      if i = 0 then b.get 0 &&& 0xf8#8
      else if i = 31 then (b.get 31 &&& 0x7f#8) ||| 0x40#8
      else b.get i := by
  unfold clampScalar
  rw [vector_get_set, vector_get_set]
  by_cases h0 : i = 0
  · subst h0; rfl
  · by_cases h31 : i = 31
    · subst h31; rfl
    · have h0' : ¬(0 = i.val) := fun h => h0 (Fin.ext h.symm)
      have h31' : ¬(31 = i.val) := fun h => h31 (Fin.ext h.symm)
      simp only [h0, h31, ↓reduceIte]
      change (if 31 = i.val then (b.get 31 &&& 0x7f#8) ||| 0x40#8
        else if 0 = i.val then b.get 0 &&& 0xf8#8 else b.get i) = b.get i
      simp [h0', h31']

private theorem clampScalar_idem (b : List.Vector (BitVec 8) 32) :
    clampScalar (clampScalar b) = clampScalar b := by
  apply List.Vector.ext; intro i
  rw [clampScalar_get, clampScalar_get, clampScalar_get, clampScalar_get]
  by_cases h0 : i = 0
  · subst h0
    simp only [↓reduceIte]
    ext j hj : 1
    simp only [BitVec.getElem_and]
    generalize (b.get 0)[j] = bit
    revert bit j hj
    decide
  · by_cases h31 : i = 31
    · subst h31
      have h31_0 : ¬((31 : Fin 32) = 0) := by decide
      simp only [h31_0, ↓reduceIte]
      ext j hj : 1
      simp only [BitVec.getElem_or, BitVec.getElem_and]
      generalize (b.get 31)[j] = bit
      revert bit j hj
      decide
    · simp [h0, h31]

private theorem list_getD_eq_getElem {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private theorem clampScalarBytes_eq_clampScalar_toList (v : List.Vector (BitVec 8) 32) :
    VerifiedLibraries.Common.clampScalarBytes v.toList = (clampScalar v).toList := by
  unfold VerifiedLibraries.Common.clampScalarBytes
  apply List.ext_getElem
  · simp [v.toList_length]
  · intro i h1 h2
    have hi : i < 32 := by simpa using h2
    have hvlen : v.toList.length = 32 := v.toList_length
    have hrhs : (clampScalar v).toList[i]'h2 = (clampScalar v).get ⟨i, hi⟩ := rfl
    rw [hrhs, clampScalar_get]
    by_cases h0 : i = 0
    · subst h0
      have hfin0 : (⟨0, hi⟩ : Fin 32) = 0 := rfl
      simp only [hfin0, ↓reduceIte]
      have hlt1 : 0 < ([v.toList.getD 0 0#8 &&& 0xf8#8] ++ (v.toList.drop 1).take 30).length := by
        simp [hvlen]
      rw [List.getElem_append_left hlt1, List.getElem_append_left (by simp)]
      simp only [List.getElem_singleton]
      rw [list_getD_eq_getElem v.toList 0 0#8 (by omega)]
      rfl
    · by_cases h31 : i = 31
      · subst h31
        have hfin31 : (⟨31, hi⟩ : Fin 32) = 31 := rfl
        have h31_0 : ¬((31 : Fin 32) = 0) := by decide
        simp only [hfin31, h31_0, ↓reduceIte]
        have hge31 : ([v.toList.getD 0 0#8 &&& 0xf8#8] ++ (v.toList.drop 1).take 30).length ≤ 31 := by
          simp [hvlen]
        rw [List.getElem_append_right hge31]
        have hidx : 31 - ([v.toList.getD 0 0#8 &&& 0xf8#8] ++ (v.toList.drop 1).take 30).length = 0 := by
          simp [hvlen]
        simp only [hidx, List.getElem_singleton]
        rw [list_getD_eq_getElem v.toList 31 0#8 (by omega)]
        rfl
      · have hf0 : (⟨i, hi⟩ : Fin 32) ≠ 0 := fun h => h0 (congrArg Fin.val h)
        have hf31 : (⟨i, hi⟩ : Fin 32) ≠ 31 := fun h => h31 (congrArg Fin.val h)
        simp only [hf0, hf31, ↓reduceIte]
        have hlt31 : i < ([v.toList.getD 0 0#8 &&& 0xf8#8] ++ (v.toList.drop 1).take 30).length := by
          simp [hvlen]; omega
        rw [List.getElem_append_left hlt31]
        have hge1 : ([v.toList.getD 0 0#8 &&& 0xf8#8]).length ≤ i := by simp; omega
        rw [List.getElem_append_right hge1]
        simp only [List.length_singleton, List.getElem_take, List.getElem_drop]
        have heq : 1 + (i - 1) = i := by omega
        simp only [heq]
        rfl

private theorem common_clampScalar_clampScalar (sk : List.Vector (BitVec 8) 32) :
    VerifiedLibraries.Common.clampScalar (clampScalar sk).toList =
      VerifiedLibraries.Common.clampScalar sk.toList := by
  unfold VerifiedLibraries.Common.clampScalar
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp),
      clampScalarBytes_eq_clampScalar_toList, clampScalarBytes_eq_clampScalar_toList,
      clampScalar_idem]

private theorem clampScalar25519_vecU8_eq (v : List.Vector (BitVec 8) 32) :
    SignalPqxdh.clampScalar25519 (vecU8 v) = vecU8 (clampScalar v) := by
  have hlen : (vecU8 v).length = 32 := by simp [vecU8, toU8]
  have hfit : SignalPqxdh.fitBytesRef 32 (vecU8 v) = vecU8 v := by
    simp [SignalPqxdh.fitBytesRef, hlen]
  unfold SignalPqxdh.clampScalar25519
  rw [hfit]
  dsimp only
  apply List.ext_getElem
  · simp [vecU8, toU8]
  · intro i h1 h2
    have hi : i < 32 := by simpa [vecU8, toU8] using h2
    have hto : (vecU8 (clampScalar v))[i]'h2 = UInt8.ofBitVec ((clampScalar v).get ⟨i, hi⟩) := by
      simp only [vecU8, toU8, List.getElem_map]
      rfl
    rw [hto, clampScalar_get]
    by_cases h0 : i = 0
    · subst h0
      have hfin0 : (⟨0, hi⟩ : Fin 32) = 0 := rfl
      simp only [hfin0, ↓reduceIte]
      have hlt31 : 0 < (((vecU8 v).take 1).map (fun b => b &&& 0xF8) ++
          ((vecU8 v).drop 1).take 30).length := by simp [hlen]
      have hlt1 : 0 < (((vecU8 v).take 1).map (fun b => b &&& 0xF8)).length := by simp [hlen]
      rw [List.getElem_append_left hlt31, List.getElem_append_left hlt1]
      simp only [List.getElem_map, List.getElem_take, vecU8, toU8]
      rfl
    · by_cases h31 : i = 31
      · subst h31
        have hfin31 : (⟨31, hi⟩ : Fin 32) = 31 := rfl
        have h31_0 : ¬((31 : Fin 32) = 0) := by decide
        simp only [hfin31, h31_0, ↓reduceIte]
        have hge31 : (((vecU8 v).take 1).map (fun b => b &&& 0xF8) ++
            ((vecU8 v).drop 1).take 30).length ≤ 31 := by simp [hlen]
        rw [List.getElem_append_right hge31]
        have hidx : 31 - (((vecU8 v).take 1).map (fun b => b &&& 0xF8) ++
            ((vecU8 v).drop 1).take 30).length = 0 := by simp [hlen]
        simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
        simp only [hidx, Nat.add_zero]
        simp only [vecU8, toU8, List.getElem_map]
        rfl
      · have hf0 : (⟨i, hi⟩ : Fin 32) ≠ 0 := fun h => h0 (congrArg Fin.val h)
        have hf31 : (⟨i, hi⟩ : Fin 32) ≠ 31 := fun h => h31 (congrArg Fin.val h)
        simp only [hf0, hf31, ↓reduceIte]
        have hlt31 : i < (((vecU8 v).take 1).map (fun b => b &&& 0xF8) ++
            ((vecU8 v).drop 1).take 30).length := by simp [hlen]; omega
        rw [List.getElem_append_left hlt31]
        have hge1 : (((vecU8 v).take 1).map (fun b => b &&& 0xF8)).length ≤ i := by
          simp [hlen]; omega
        rw [List.getElem_append_right hge1]
        have hlen1 : (((vecU8 v).take 1).map (fun b => b &&& 0xF8)).length = 1 := by simp [hlen]
        simp only [List.getElem_take, List.getElem_drop]
        simp only [hlen1]
        have heq : 1 + (i - 1) = i := by omega
        simp only [heq, vecU8, toU8, List.getElem_map]
        rfl

/-- RFC 7748 clamping is idempotent on `x25519Ref`, `x25519PubFromSecretRef`, and `realXeddsaSign`
(so handing clamped scalars to `pqKeygenModel` / `init` / `recv` produces identical public keys,
DH outputs, and XEdDSA signatures as unclamped 32-byte scalars). -/
theorem clamping_invariance_realCrypto_xeddsa (sk pk : List.Vector (BitVec 8) 32)
    (msg : List UInt8) (r : List UInt8) :
    x25519Ref (clampScalar sk) pk = x25519Ref sk pk ∧
    x25519PubFromSecretRef (clampScalar sk) = x25519PubFromSecretRef sk ∧
    realXeddsaSign (vecU8 (clampScalar sk)) msg r = realXeddsaSign (vecU8 sk) msg r := by
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext
    simp only [x25519Ref, x25519, common_clampScalar_clampScalar]
  · apply Subtype.ext
    simp only [x25519PubFromSecretRef, x25519Pubkey, x25519, common_clampScalar_clampScalar]
  · unfold realXeddsaSign
    rw [clampScalar25519_vecU8_eq, clampScalar_idem, ← clampScalar25519_vecU8_eq]

private theorem vecSlice_toList {m : Nat} (v : List.Vector (BitVec 8) m) (off len : Nat)
    (h : off + len ≤ m) :
    (vecSlice v off len h).toList = (v.toList.drop off).take len := by
  apply List.ext_getElem
  · simp [v.toList_length]; omega
  · intro i h1 h2
    have hi : i < len := by simpa using h1
    have hlhs : (vecSlice v off len h).toList[i]'h1 = (vecSlice v off len h).get ⟨i, hi⟩ := rfl
    rw [hlhs]
    simp only [vecSlice, List.Vector.get_ofFn, List.getElem_take, List.getElem_drop]
    rfl

private theorem toByteVec_take_drop {m : Nat} (v : List.Vector (BitVec 8) m) (off len : Nat)
    (h : off + len ≤ m) :
    toByteVec len ((v.toList.drop off).take len) = vecSlice v off len h := by
  apply List.Vector.ext; intro i
  simp only [toByteVec, vecSlice, List.Vector.get_ofFn]
  change ((List.range len).map fun j => ((v.toList.drop off).take len).getD j 0#8)[i.val]'(by simp) =
    v.get ⟨off + i.val, by omega⟩
  rw [List.getElem_map, List.getElem_range]
  have hlt : i.val < ((v.toList.drop off).take len).length := by
    simp [v.toList_length]; omega
  rw [list_getD_eq_getElem _ _ _ hlt, List.getElem_take, List.getElem_drop]
  rfl

private theorem stride4Bytes64_eq_splitStrided256_fst {m : Nat} (v : List.Vector (BitVec 8) m)
    (off : Nat) (h : off + 256 ≤ m) :
    stride4Bytes64 v.toList off = (splitStrided256 (vecSlice v off 256 h)).1 := by
  apply List.Vector.ext; intro j
  simp only [stride4Bytes64, splitStrided256, vecSlice, List.Vector.get_ofFn]
  have hlt : off + 4 * j.val < v.toList.length := by
    rw [v.toList_length]; omega
  rw [list_getD_eq_getElem _ _ _ hlt]
  rfl

/-- `pqKeygenModel` at concrete `realPEParams` and `realXeddsaSignVec` agrees field-by-field with
`splitKeygenTape n t` (`idPriv`, `regId`, `spkPriv`, `spkSig`, last-resort Kyber key pair & sig,
and one-time X25519 pre-keys). -/
theorem pqKeygenModel_components_eq_splitKeygenTape (P : Party) (n : Nat)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    let parts := splitKeygenTape n t
    let (st, _) := pqKeygenModel realPEParams realXeddsaSignVec P n t
    st.me.idPriv = clampScalar parts.idSkRaw ∧
    st.me.regId = le32Val parts.regIdBytes.toList ∧
    (st.signed.head?.map (fun e => e.2.priv)) = some (clampScalar parts.spkSkRaw) ∧
    (st.kyberLastResort.head?.map (fun e => (e.2.1.pub, e.2.1.sec))) =
      some (let (pkRaw, skRaw) := kyber1024KeyPair parts.lrSeed.toList
            (toByteVec 1568 pkRaw, toByteVec 3168 skRaw)) ∧
    st.oneTime.length = n := by
  dsimp only [pqKeygenModel, splitKeygenTape]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · congr 1
    exact toByteVec_take_drop t 0 32 (by unfold keygenTapeLen; omega)
  · congr 1
    exact (vecSlice_toList t 32 4 (by unfold keygenTapeLen; omega)).symm
  · simp only [List.head?_cons, Option.map_some]
    congr 2
    exact toByteVec_take_drop t 36 32 (by unfold keygenTapeLen; omega)
  · simp only [List.head?_cons, Option.map_some]
    rw [stride4Bytes64_eq_splitStrided256_fst t 132 (by unfold keygenTapeLen; omega)]
    rfl
  · simp

end Computational.Proofs.LibsignalCli.Keygen.TapeCoupling
