/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.SerList  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.MacroWord.DesComb
public import Computational.Proofs.WordRAM.Compile.MacroWord.DesList  -- proof-setup: allow-public-import

/-!
# Total serializers / deserializers for table-free types (`OpNonFlat`)

**Not trusted.** Salvaged from `bf4b7760759` (`Compile/Templates/OpCall/OpNonFlat.lean`, sections 1-2;
the `OpCall`/`CodeSize` assembly of sections 3-4 is replaced by `MacroExt`).

* `serNoTbl` / `desNoTbl`: total (de)serializers for any `t.NoTbl`, fast-pathing `tyFlat`
  subtrees to `serFlat` / `desFlat` (`serNoTbl_of_flat`, `desNoTbl_of_flat`) and composing
  `serProd`/`serOpt`/`serSum`/`serList` and `desProd`/`desOpt`/`desSum`/`desList`.
* Scratch stack: `serNoTblStk t ≤ 2 * tyNodes t`.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec LawfulBitCodec RAMInstr)
open ReductionDsl (Sig Ty Ops Samplers SigCodec opMacros opSampMacros bits atomicSig
  AtomicPureOp atomicPureOps AtomicSpqrKemOp atomicSpqrKemOps spqrChainT spqrStatePartsT
  ghostPartsT)
open CryptoGames.LibsignalSession (Crypto)
open CryptoVerification.LibsignalSpqrV1 (MlKem)

namespace Computational.Proofs.WordRAM.Compile.MacroWord.OpNonFlat

open Computational.Proofs.WordRAM.DslBitCodecProofs (SigCodec.Lawful
  atomicSig_lawful tyFlat tyNodes)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rT rONE rZ rN)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (SerI DesI serFlat desFlat
  serFlat_len_le desFlat_len_le)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (prodP1 prodP2 serProdCode
  serProd armP tagP serOptCode serOpt ldT serSumCode serSum)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerList (preL bodyP1 bodyP2
  serListCode serList)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (desRestoreR desTagPre
  desProdP1 desProdP2 desProdCode desProd desOptArmP desOptCode desOpt desSumArmP desSumCode
  desSum)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesList (desPreL desBodyP1 desBodyP2
  desListCode desList)

/-! ## 1. Total `NoTbl` serializers and deserializers -/

section NoTblCodec

variable {S : Sig}

/-- Constructive decision procedure for `tyFlat t`. -/
@[expose] def decTyFlat : (t : Ty S) → Decidable (tyFlat t)
  | .base _ => isTrue trivial
  | .unit => isTrue trivial
  | .bool => isTrue trivial
  | .nat => isTrue trivial
  | .opt t => decTyFlat t
  | .prod t u =>
      letI := decTyFlat t
      letI := decTyFlat u
      inferInstanceAs (Decidable (tyFlat t ∧ tyFlat u))
  | .sum t u =>
      letI := decTyFlat t
      letI := decTyFlat u
      inferInstanceAs (Decidable (tyFlat t ∧ tyFlat u))
  | .list _ => isFalse id
  | .tbl _ => isFalse id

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
      if hf : tyFlat (.opt t) then serFlat w hw (.opt t) hf
      else serOpt (serNoTbl w hw t ht)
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
      if hf : tyFlat (.opt t) then desFlat w hw (.opt t) hf
      else desOpt (desNoTbl w hw t ht)
  | .prod t u, ht =>
      if hf : tyFlat (.prod t u) then desFlat w hw (.prod t u) hf
      else desProd (desNoTbl w hw t ht.1) (desNoTbl w hw u ht.2)
  | .sum t u, ht =>
      if hf : tyFlat (.sum t u) then desFlat w hw (.sum t u) hf
      else desSum (desNoTbl w hw t ht.1) (desNoTbl w hw u ht.2)
  | .list t, ht => desList (desNoTbl w hw t ht)
  | .tbl _, ht => ht.elim

/-- On flat types, `serNoTbl` coincides with `serFlat`. -/
theorem serNoTbl_of_flat [SigCodec S] (w : Nat) (hw : 0 < w) :
    ∀ (t : Ty S) (ht : t.NoTbl) (hf : tyFlat t), serNoTbl w hw t ht = serFlat w hw t hf
  | .base _, _, _ => rfl
  | .unit, _, _ => rfl
  | .bool, _, _ => rfl
  | .nat, _, _ => rfl
  | .opt _, _, hf => by simp [serNoTbl, hf]
  | .prod _ _, _, hf => by simp [serNoTbl, hf]
  | .sum _ _, _, hf => by simp [serNoTbl, hf]
  | .list _, _, hf => hf.elim
  | .tbl _, _, hf => hf.elim

/-- On flat types, `desNoTbl` coincides with `desFlat`. -/
theorem desNoTbl_of_flat [SigCodec S] (w : Nat) (hw : 0 < w) :
    ∀ (t : Ty S) (ht : t.NoTbl) (hf : tyFlat t), desNoTbl w hw t ht = desFlat w hw t hf
  | .base _, _, _ => rfl
  | .unit, _, _ => rfl
  | .bool, _, _ => rfl
  | .nat, _, _ => rfl
  | .opt _, _, hf => by simp [desNoTbl, hf]
  | .prod _ _, _, hf => by simp [desNoTbl, hf]
  | .sum _ _, _, hf => by simp [desNoTbl, hf]
  | .list _, _, hf => hf.elim
  | .tbl _, _, hf => hf.elim

/-! ## 2. Scratch stack -/

/-- Closed-form scratch stack depth of `serNoTbl` (independent of `w` and `[SigCodec S]`). -/
@[expose] def serNoTblStk : Ty S → Nat
  | .base _ | .unit | .bool | .nat => 0
  | .opt t => if tyFlat (.opt t) then 0 else serNoTblStk t
  | .prod t u => if tyFlat (.prod t u) then 0 else max (serNoTblStk t + 1) (serNoTblStk u)
  | .sum t u => if tyFlat (.sum t u) then 0 else max (serNoTblStk t) (serNoTblStk u)
  | .list t => serNoTblStk t + 2
  | .tbl _ => 0

theorem serNoTbl_stk_eq [SigCodec S] (w : Nat) (hw : 0 < w) :
    ∀ (t : Ty S) (ht : t.NoTbl), (serNoTbl w hw t ht).stk = serNoTblStk t
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => rfl
  | .opt t, ht => by
      simp only [serNoTbl, serNoTblStk]
      split
      · rfl
      · exact serNoTbl_stk_eq w hw t ht
  | .prod t u, ht => by
      simp only [serNoTbl, serNoTblStk]
      split
      · rfl
      · simp [serProd, serNoTbl_stk_eq w hw t ht.1, serNoTbl_stk_eq w hw u ht.2]
  | .sum t u, ht => by
      simp only [serNoTbl, serNoTblStk]
      split
      · rfl
      · simp [serSum, serNoTbl_stk_eq w hw t ht.1, serNoTbl_stk_eq w hw u ht.2]
  | .list t, ht => by
      simp [serNoTbl, serNoTblStk, serList, serNoTbl_stk_eq w hw t ht]
  | .tbl _, ht => ht.elim

theorem serNoTblStk_of_flat : ∀ (t : Ty S), tyFlat t → serNoTblStk t = 0
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => rfl
  | .opt _, hf => by simp [serNoTblStk, hf]
  | .prod _ _, hf => by simp [serNoTblStk, hf]
  | .sum _ _, hf => by simp [serNoTblStk, hf]
  | .list _, hf => hf.elim
  | .tbl _, hf => hf.elim

/-- `serNoTblStk t ≤ 2 * tyNodes t` for every type `t`. -/
theorem serNoTblStk_le : ∀ t : Ty S, serNoTblStk t ≤ 2 * tyNodes t
  | .base _ | .unit | .bool | .nat | .tbl _ => Nat.zero_le _
  | .opt t => by
      have ih := serNoTblStk_le t
      simp only [serNoTblStk, tyNodes]
      split <;> omega
  | .prod t u => by
      have iht := serNoTblStk_le t
      have ihu := serNoTblStk_le u
      have hpu := tyNodes_pos u
      simp only [serNoTblStk, tyNodes]
      split <;> omega
  | .sum t u => by
      have iht := serNoTblStk_le t
      have ihu := serNoTblStk_le u
      simp only [serNoTblStk, tyNodes]
      split <;> omega
  | .list t => by
      have ih := serNoTblStk_le t
      simp only [serNoTblStk, tyNodes]
      omega

theorem serNoTbl_stk_le [SigCodec S] (w : Nat) (hw : 0 < w) (t : Ty S) (ht : t.NoTbl) :
    (serNoTbl w hw t ht).stk ≤ 2 * tyNodes t := by
  rw [serNoTbl_stk_eq]
  exact serNoTblStk_le t

end NoTblCodec

end Computational.Proofs.WordRAM.Compile.MacroWord.OpNonFlat
