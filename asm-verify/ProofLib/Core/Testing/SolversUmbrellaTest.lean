/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Solvers
meta import ProofLib.Core.Solvers

/-!
# Standalone Umbrella Smoke & Regression Tests (`ProofLib.Core.Testing.SolversUmbrellaTest`)

- **Layer / Role**: Untrusted regression test (`ProofLibCoreTesting`, zero `Arm64` / `ProofLib.Arm64`
  dependencies).
- **Purpose**: Verifies that importing only `ProofLib.Core.Solvers` (and `meta import
  ProofLib.Core.Solvers`) exposes every ISA-agnostic pure solver (`list_solve`, `nat_ring`,
  `nat_divmod`, `cond_solve`, `list_sum_solve`, `cursor_solve`, `bound_solve`, `nat_max_le`,
  `BitSchema`/`bit_schema_solve`, and `supp_solve`/`@[supp_simp]`/`@[supp_inv]`) with zero extra
  axioms.
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.Testing.SolversUmbrellaTest

open AtomSep.Solvers

theorem list_solve_smoke (xs : List (BitVec 8)) (n m : Nat) :
    xs.take n ++ (xs.drop n).take m = xs.take (n + m) := by
  list_solve

theorem nat_ring_smoke (a b : Nat) :
    (a + b) * (a + b) = a * a + 2 * a * b + b * b := by
  nat_ring

theorem nat_divmod_smoke (a b : BitVec 8) :
    (a.toNat + b.toNat) % 65536 = a.toNat + b.toNat := by
  nat_divmod

theorem cond_solve_smoke (a b c : Nat) (h1 : a + 3 ≤ b) (h2 : b < c) :
    (if a < c then (if b ≤ a then 0 else a + b) else 99) = a + b := by
  cond_solve

theorem list_sum_solve_smoke (xs : List Nat) (f g : Nat → Nat) :
    (xs.map fun x => 3 * f x + 2 * g x + 1).sum =
      3 * (xs.map f).sum + 2 * (xs.map g).sum + xs.length := by
  list_sum_solve

theorem cursor_solve_smoke (hdr payload crc : List (BitVec 8)) (n : Nat) (hn : hdr.length = n) :
    (hdr ++ payload ++ crc).take n = hdr := by
  cursor_solve

theorem bound_solve_smoke (q : Nat) (hq : 2 * (q + 1) + 25002 < 2 ^ 32) :
    (q + 1) * 25001 < 2 ^ 60 := by
  bound_solve

theorem nat_max_le_smoke (a : Nat) :
    max (a + 16) 32 ≤ max (a + 32) 48 := by
  nat_max_le

theorem bit_schema_solve_smoke (b : BitVec 8) (rest : List (BitVec 8)) :
    BitSchema.byte.decode (BitSchema.byte.encode b ++ rest) = some (b, rest) := by
  bit_schema_solve

theorem supp_solve_smoke (x : Nat) (hx : x ≤ 10)
    (r : Nat) (h : (some (x + 1) : Option Nat) = some r) :
    r ≤ 11 := by
  supp_solve

-- Verify `meta import ProofLib.Core.Solvers` exposes solver meta-phase helpers.
private meta def metaImportSmoke := @AtomSep.Solvers.tryCloseNatMaxLe?

-- Negative regression: `nat_ring` must fail cleanly on a false polynomial claim.
/--
error: nat_ring: normalized `Nat` polynomials do not match
  LHS: a + 1
  RHS: a + 2
-/
#guard_msgs in
theorem nat_ring_false_fails (a : Nat) : a + 1 = a + 2 := by
  nat_ring

end ProofLib.Core.Testing.SolversUmbrellaTest
