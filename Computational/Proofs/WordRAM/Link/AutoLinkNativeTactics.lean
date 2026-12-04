/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import

/-!
# Lightweight Register-Update & Address-Range Tactics for Word-RAM Linkers (`AutoLinkNativeTactics`)

Untrusted proof-automation module for `Computational/Proofs/WordRAM/Link/**`.
Provides fast, shape-dispatched lemmas and macros (`ram_simp_fin`, `ram_ne`, `ram_upd`,
`ram_not_mem`, `ico_subset`) that eliminate manual `Function.update_of_ne (sysReg_ne (by decide))`
cascades and `Finset.Ico` membership boilerplate across straight-line and segmented linker proofs.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics

open _root_.MainSecurity (RAMBinOp RAMData)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec (straightData)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (capReg fA fR linkRegs
  regALen regAOut regAPtr regBank regBankSz regCap0 regCap1 regCap2 regCap3 regCur regOne
  regOutLen regOutPtr regPaused regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero
  sysReg)

/-- Typed `Function.update_self` specialized to `Fin (linkRegs r_R r_A)` registers so `ram_upd`
never touches `ℕ → ℕ` memory updates. -/
theorem regUpdate_self {r_R r_A : ℕ} {β : Type} (f : Fin (linkRegs r_R r_A) → β)
    (a : Fin (linkRegs r_R r_A)) (v : β) :
    Function.update f a v a = v :=
  Function.update_self a v f

/-- Typed `Function.update_of_ne` specialized to `Fin (linkRegs r_R r_A)` registers. -/
theorem regUpdate_of_ne {r_R r_A : ℕ} {β : Type} (f : Fin (linkRegs r_R r_A) → β)
    {a b : Fin (linkRegs r_R r_A)} (v : β) (h : b ≠ a) :
    Function.update f a v b = f b :=
  Function.update_of_ne h v f

/-- Exact `Fin.val` formula for `capReg j`, allowing `omega` to discharge `capReg j ≠ r` without
case-splitting `j : Fin 4`. -/
theorem capReg_val {r_R r_A : ℕ} (j : Fin 4) :
    (NativePhaseReloc.capReg (r_R := r_R) (r_A := r_A) j).val = 6 + j.val := by
  rcases j with ⟨_ | _ | _ | _ | _, hj⟩ <;>
    (simp [NativePhaseReloc.capReg, NativePhaseReloc.regCap0, NativePhaseReloc.regCap1,
      NativePhaseReloc.regCap2, NativePhaseReloc.regCap3, NativePhaseReloc.sysReg]; try omega)

/-- Unfold standard `NativePhaseReloc` register definitions (plus optional extra lemmas) at an
optional location (`at h` or the target) to expose `Fin.val` arithmetic. -/
macro "ram_simp_fin" "[" ds:Lean.Parser.Tactic.simpLemma,* "]"
    loc:(Lean.Parser.Tactic.location)? : tactic => do
  let dsArr := ds.getElems.push (← `(Lean.Parser.Tactic.simpLemma| Fin.val_mk))
  `(tactic|
    simp only [
      $dsArr:simpLemma,*,
      AutoLinkNativeTactics.capReg_val,
      NativePhaseReloc.sysReg, NativePhaseReloc.fR, NativePhaseReloc.fA,
      NativePhaseReloc.linkRegs,
      NativePhaseReloc.regZero, NativePhaseReloc.regOne, NativePhaseReloc.regW,
      NativePhaseReloc.regBank, NativePhaseReloc.regBankSz,
      NativePhaseReloc.regAPtr, NativePhaseReloc.regALen, NativePhaseReloc.regAOut,
      NativePhaseReloc.regOutPtr, NativePhaseReloc.regOutLen,
      NativePhaseReloc.regStage, NativePhaseReloc.regSrcB,
      NativePhaseReloc.regCur, NativePhaseReloc.regPaused, NativePhaseReloc.regRetIdx,
      NativePhaseReloc.regTmp1, NativePhaseReloc.regTmp2, NativePhaseReloc.regTmp3,
      NativePhaseReloc.regCap0, NativePhaseReloc.regCap1, NativePhaseReloc.regCap2,
      NativePhaseReloc.regCap3] $(loc)?)

/-- Parameterless `ram_simp_fin` unfolding only the standard `NativePhaseReloc` register set. -/
macro "ram_simp_fin" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| ram_simp_fin [] $(loc)?)

/-- Variant of `ram_ne` accepting additional module-local register definitions (e.g. `regAbortPtr`,
`embA2`, `regHubWrap`, `embStage`) to unfold before `omega`. -/
macro "ram_ne" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  let dsArr := ds.getElems
  `(tactic| (
    first
    | (intro _hEq
       have _hv := congrArg Fin.val _hEq
       ram_simp_fin [$dsArr,*] at _hv
       first | (clear * - _hv; omega) | omega)
    | (exact absurd (by assumption : (_ : Fin _) = (_ : Fin _)) (by
         intro _hEq
         have _hv := congrArg Fin.val _hEq
         ram_simp_fin [$dsArr,*] at _hv
         first | (clear * - _hv; omega) | omega))))

/-- Discharge register disequalities `r₁ ≠ r₂` (or `False` with a `Fin _` equality hypothesis) in
`Fin (linkRegs r_R r_A)` by unfolding standard register definitions to `Fin.val` arithmetic and
running `omega` on `_hv` alone (clearing unrelated hypotheses for speed). -/
macro "ram_ne" : tactic => `(tactic| ram_ne [])

/-- Variant of `ram_upd` accepting module-local register definitions (e.g. `regAbortPtr`, `embA2`). -/
macro "ram_upd" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  let dsArr := ds.getElems
  `(tactic| (
    dsimp only [AutoLinkNativeRamExec.straightData, MainSecurity.RAMData.set,
      MainSecurity.RAMBinOp.eval]
    repeat (first
      | rw [AutoLinkNativeTactics.regUpdate_self]
      | focus (
          rw [AutoLinkNativeTactics.regUpdate_of_ne]
          try swap
          intro _hEq
          have _hv := congrArg Fin.val _hEq
          ram_simp_fin [$dsArr,*] at _hv
          clear * - _hv; omega))))

/-- Reduce register lookups through `straightData` / `RAMData.set` chains automatically. -/
macro "ram_upd" : tactic => `(tactic| ram_upd [])

/-- Prove `r ∉ [r₁, ..., rₖ]` in `Fin (linkRegs r_R r_A)` by unfolding standard and extra register
definitions to `Fin.val` arithmetic and closing with `omega`. -/
macro "ram_not_mem" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  let dsArr := ds.getElems
  `(tactic| (
    ram_simp_fin [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, $dsArr,*]
    intro _hMem
    first | (clear * - _hMem; omega) | omega))

/-- Parameterless `ram_not_mem` unfolding only the standard `NativePhaseReloc` register set. -/
macro "ram_not_mem" : tactic => `(tactic| ram_not_mem [])

/-- Prove `Finset.Ico` / `Finset.union` / `Finset.insert` / `Finset.range` membership goals by
splitting `Or` disjunctions and discharging membership atoms or linear arithmetic with `omega`. -/
macro "ico_subset" : tactic =>
  `(tactic| (
    intro _x _hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico, Finset.mem_range] at _hx ⊢
    repeat' (refine Or.elim _hx ?_ ?_ <;> (clear _hx; intro _hx))
    all_goals first
      | simp only [_hx, true_or, or_true]
      | omega))

end Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics
