/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0

/-!
# Pure NEON NTT Base-Case Chunk & Dot-Product Bridges (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure`)

Proves bit-exact equivalence of the 47-instruction `P5` NEON vector pipeline (`+0x0ca0..+0x0d88`)
to `CryptoGames.MLKEM.neonPolyNttMul16` (delegating to `Ntt1024Dot0.nttMulNeonPair_swap_eq`)
and the 3-way accumulator fold to `mlkem768Encaps2List`'s `dot` polynomial (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure

open CryptoGames.MLKEM (Poly16 neonPolyNttMul16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 dup8x16 fin8_cases ext_lane16 PolyVec128 lane16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h simdExt16b
  simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s simdSmull4s simdSmlal4s
  lane16_simdAdd8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (simdRev64_4s simdUzp1_4s simdIns16)

@[expose] def unshufflePair (ev od : BitVec 128) : BitVec 128 × BitVec 128 :=
  let v4 := simdTrn1_8h ev od
  let v2 := simdTrn2_8h ev od
  let v3 := simdTrn1_4s v4 v2
  let v2' := simdTrn2_4s v4 v2
  (simdUzp1_4s v3 (simdRev64_4s v3), simdUzp1_4s v2' (simdRev64_4s v2'))

@[expose] def nttMulChunkVecs (lhs0 lhs1 rhs0 rhs1 : BitVec 128)
    (z0 z1 z2 z3 : BitVec 16) : BitVec 128 × BitVec 128 :=
  let v17 := dup8x16 62209#16
  let v18 := dup8x16 3329#16
  let v20 := simdIns16 (simdIns16 (simdIns16 ((z0.zeroExtend 32).zeroExtend 128) 1 z2) 2 (-z0)) 3 (-z2)
  let v21 := simdIns16 (simdIns16 (simdIns16 ((z1.zeroExtend 32).zeroExtend 128) 1 z3) 2 (-z1)) 3 (-z3)
  let v6 := simdTrn2_8h lhs0 lhs1
  let v2 := simdTrn1_8h lhs0 lhs1
  let v7 := simdTrn2_8h rhs0 rhs1
  let v4 := simdTrn1_8h rhs0 rhs1
  let v16a := simdMul8h v6 v7
  let v19a := simdSqdmulh8h v6 v7
  let v3a := simdSmull4s false v4 v6
  let v6a := simdSmull4s true v4 v6
  let v16b := simdMul8h v16a v17
  let v19b := simdSshr8h v19a 1
  let v3b := simdSmlal4s false v3a v7 v2
  let v6b := simdSmlal4s true v6a v7 v2
  let v16c := simdSub8h v19b (simdSshr8h (simdSqdmulh8h v16b v18) 1)
  let v5a := simdExt16b v16c v16c 8
  let v16d := simdSmlal4s false (simdSmull4s false v16c v20) v4 v2
  let v5b := simdSmlal4s true (simdSmull4s false v5a v21) v4 v2
  let oddLo := simdTrn1_8h v3b v6b
  let oddHi := simdTrn2_8h v3b v6b
  let evLo := simdTrn1_8h v16d v5b
  let evHi := simdTrn2_8h v16d v5b
  let oddRed := simdSub8h oddHi (simdSshr8h (simdSqdmulh8h (simdMul8h oddLo v17) v18) 1)
  let evRed := simdSub8h evHi (simdSshr8h (simdSqdmulh8h (simdMul8h evLo v17) v18) 1)
  unshufflePair evRed oddRed

theorem nttMulChunkVecs_eq_polyVec128 (lhs rhs : Poly16) (c : Nat) (hc : c < 16) :
    nttMulChunkVecs
      (PolyVec128 lhs ⟨2 * c, by omega⟩) (PolyVec128 lhs ⟨2 * c + 1, by omega⟩)
      (PolyVec128 rhs ⟨2 * c, by omega⟩) (PolyVec128 rhs ⟨2 * c + 1, by omega⟩)
      (zetaTableAt (64 + 4 * c)) (zetaTableAt (64 + 4 * c + 1))
      (zetaTableAt (64 + 4 * c + 2)) (zetaTableAt (64 + 4 * c + 3)) =
    (PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨2 * c, by omega⟩,
     PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨2 * c + 1, by omega⟩) :=
  Ntt1024Dot0.nttMulNeonPair_swap_eq hc rfl rfl lhs rhs

theorem dotFold3_eq_polyVec128 (tHat rHat : Array Poly16) (vIdx : Fin 32) :
    let prod0 := neonPolyNttMul16 (tHat.getD 0 #[]) (rHat.getD 0 #[])
    let prod1 := neonPolyNttMul16 (tHat.getD 1 #[]) (rHat.getD 1 #[])
    let prod2 := neonPolyNttMul16 (tHat.getD 2 #[]) (rHat.getD 2 #[])
    let dot : Poly16 := (List.range 3).foldl
      (fun acc j =>
        let prod := neonPolyNttMul16 (tHat.getD j #[]) (rHat.getD j #[])
        Array.ofFn (n := 256) fun ⟨i, _⟩ => acc.getD i 0#16 + prod.getD i 0#16)
      (Array.replicate 256 0#16)
    simdAdd8h (PolyVec128 prod2 vIdx)
      (simdAdd8h (PolyVec128 prod1 vIdx)
        (simdAdd8h (PolyVec128 prod0 vIdx) 0#128)) =
    PolyVec128 dot vIdx := by
  dsimp only
  have hr3 : List.range 3 = [0, 1, 2] := rfl
  rw [hr3]
  dsimp only [List.foldl_cons, List.foldl_nil]
  apply ext_lane16; intro lane
  have hzero : lane16 0#128 lane = 0#16 := by
    induction lane using fin8_cases <;> rfl
  have hofFn (f : Fin 256 → BitVec 16) (i : Nat) (hi : i < 256) :
      (Array.ofFn f).getD i 0#16 = f ⟨i, hi⟩ := by
    simp [Array.getD, hi]
  have hrep (i : Nat) (hi : i < 256) :
      (Array.replicate 256 0#16).getD i 0#16 = 0#16 := by
    simp [Array.getD, hi]
  simp only [lane16_simdAdd8h, lane16_polyVec128, hzero, hofFn, hrep,
    show 8 * vIdx.val + lane.val < 256 by omega]
  rw [BitVec.add_comm _ 0#16,
      BitVec.add_comm ((neonPolyNttMul16 (tHat.getD 1 #[]) (rHat.getD 1 #[])).getD _ 0#16) _,
      BitVec.add_comm ((neonPolyNttMul16 (tHat.getD 2 #[]) (rHat.getD 2 #[])).getD _ 0#16) _]

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure
