/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.SerList  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.DesComb  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.DesList  -- proof-setup: allow-public-import

/-!
# Total serializers / deserializers for table-free types (`OpNonFlat`)

**Not trusted.**
-/

public section

set_option autoImplicit false

open ReductionDsl (Sig Ty SigCodec)

namespace Computational.Proofs.WordRAM.Compile.MacroWord.OpNonFlat

open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (SerI DesI serFlat desFlat)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (serProd serOpt serSum)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerList (serList)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (desProd desOpt desSum)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesList (desList)

variable {S : Sig}

/-- Constructive decision procedure for `tyFlat t`. -/
@[expose] def decTyFlat : (t : Ty S) → Decidable (tyFlat t)
  | .base _ | .unit | .bool | .nat => isTrue trivial
  | .opt t => decTyFlat t
  | .prod t u | .sum t u =>
      letI := decTyFlat t; letI := decTyFlat u
      inferInstanceAs (Decidable (tyFlat t ∧ tyFlat u))
  | .list _ | .tbl _ => isFalse id

instance instDecidableTyFlat (t : Ty S) : Decidable (tyFlat t) := decTyFlat t

theorem tyNodes_pos : ∀ t : Ty S, 1 ≤ tyNodes t
  | .base _ | .unit | .bool | .nat => le_rfl
  | .opt t | .list t | .tbl t => Nat.le_add_left 1 (tyNodes t)
  | .prod t u | .sum t u => Nat.le_add_left 1 (tyNodes t + tyNodes u)

/-- Total `SerI` for any table-free type `t.NoTbl`, fast-pathing flat subtrees to `serFlat`. -/
@[expose] def serNoTbl [SigCodec S] (w : Nat) (hw : 0 < w) : (t : Ty S) → t.NoTbl → SerI w t
  | .base b, _ => serFlat w hw (.base b) trivial
  | .unit, _ => serFlat w hw .unit trivial
  | .bool, _ => serFlat w hw .bool trivial
  | .nat, _ => serFlat w hw .nat trivial
  | .opt t, ht =>
      if hf : tyFlat (.opt t) then serFlat w hw (.opt t) hf else serOpt (serNoTbl w hw t ht)
  | .prod t u, ht =>
      if hf : tyFlat (.prod t u) then serFlat w hw (.prod t u) hf
      else serProd (serNoTbl w hw t ht.1) (serNoTbl w hw u ht.2)
  | .sum t u, ht =>
      if hf : tyFlat (.sum t u) then serFlat w hw (.sum t u) hf
      else serSum (serNoTbl w hw t ht.1) (serNoTbl w hw u ht.2)
  | .list t, ht => serList (serNoTbl w hw t ht)
  | .tbl _, ht => ht.elim

/-- Total `DesI` for any table-free type `t.NoTbl`, fast-pathing flat subtrees to `desFlat`. -/
@[expose] def desNoTbl [SigCodec S] (w : Nat) (hw : 0 < w) : (t : Ty S) → t.NoTbl → DesI w t
  | .base b, _ => desFlat w hw (.base b) trivial
  | .unit, _ => desFlat w hw .unit trivial
  | .bool, _ => desFlat w hw .bool trivial
  | .nat, _ => desFlat w hw .nat trivial
  | .opt t, ht =>
      if hf : tyFlat (.opt t) then desFlat w hw (.opt t) hf else desOpt (desNoTbl w hw t ht)
  | .prod t u, ht =>
      if hf : tyFlat (.prod t u) then desFlat w hw (.prod t u) hf
      else desProd (desNoTbl w hw t ht.1) (desNoTbl w hw u ht.2)
  | .sum t u, ht =>
      if hf : tyFlat (.sum t u) then desFlat w hw (.sum t u) hf
      else desSum (desNoTbl w hw t ht.1) (desNoTbl w hw u ht.2)
  | .list t, ht => desList (desNoTbl w hw t ht)
  | .tbl _, ht => ht.elim

theorem serNoTbl_stk_le [SigCodec S] (w : Nat) (hw : 0 < w) :
    ∀ (t : Ty S) (ht : t.NoTbl), (serNoTbl w hw t ht).stk ≤ 2 * tyNodes t
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => Nat.zero_le _
  | .opt t, ht => by
      have ih := serNoTbl_stk_le w hw t ht
      simp only [serNoTbl, tyNodes]; split <;> [exact Nat.zero_le _; (dsimp only [serOpt]; omega)]
  | .prod t u, ht => by
      have iht := serNoTbl_stk_le w hw t ht.1
      have ihu := serNoTbl_stk_le w hw u ht.2
      have hpu := tyNodes_pos u
      simp only [serNoTbl, tyNodes]; split <;> [exact Nat.zero_le _; (dsimp only [serProd]; omega)]
  | .sum t u, ht => by
      have iht := serNoTbl_stk_le w hw t ht.1
      have ihu := serNoTbl_stk_le w hw u ht.2
      simp only [serNoTbl, tyNodes]; split <;> [exact Nat.zero_le _; (dsimp only [serSum]; omega)]
  | .list t, ht => by
      have ih := serNoTbl_stk_le w hw t ht
      simp only [serNoTbl, serList, tyNodes]; omega
  | .tbl _, ht => ht.elim

end Computational.Proofs.WordRAM.Compile.MacroWord.OpNonFlat
