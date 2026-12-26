/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.Musl.Proofs.Pure.Qsort
public import VerifiedLibraries.Musl.Proofs.Pure.QsortAlgo
public import VerifiedLibraries.Musl.Proofs.Qsort.Defs
public import VerifiedLibraries.Musl.Proofs.Qsort.BodyAtom
public import VerifiedLibraries.Musl.Proofs.Qsort.CcTable
public import VerifiedLibraries.Musl.Generated.QsortBodyV4Shards.Meta
import ProofLib.Arm64.Sep.Tactics

/-!
# Shared ProofLib V5 Helpers for `qsort` Body Regions (`VerifiedLibraries.Musl.Proofs.Qsort.Swap`)

Shared Tier 0 (`MidProg`) context, `arm64V4Arch` bridge, byte-swap invariants and `wpOps`
steppers, comparator/subroutine call helpers, and PDQ workstack/frame split-and-pack lemmas
consumed by all five `qsort` body sub-region provers (`InsertionSort`, `Heapsort`,
`PartitionLeft`, `PartitionBlock`, `Ninther`) and `Top.lean`:

1. Canonical `qsortBodyFn`, `qsortBodyEnvCtx`, `qsortBodyMidCtx`, `QsortWpBlk`, and
   `wpBlockTerm_arm64_of_progArch_empty` / `arm64ExtSound_qsortBodyEnvCtx`.
2. Pure & separation-logic byte-swap prefix invariant `rowsBytesSwapPrefix` (uniform for
   `i = j` and `i ≠ j`) and `ptsTo_swap_byte_step` / `wpOps` load-store helpers.
3. Ergonomic 1-step call lemmas `wpOps_qsortCmp`, `wpOps_qsortBreakPatterns`, and
   `wpOps_qsortPartialInsertionSort`.
4. Workstack push/pop (`qsortWorkstackOwn_push_*`, `qsortWorkstackOwn_pop_*`) and
   `QsortConstOwn` / `QsortActiveOwn` / `QsortScratchOwn` framing helpers.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.QsortBodyV4

public section

/-! ## 1. Canonical `qsortBodyFn`, Environment Context, `QsortWpBlk`, & `arm64V4Arch` Bridge -/

/-- Interned `SymId` assigned to `qsortWrapAtomId` in `qsortBody_hints.dataRefs`. -/
@[expose] def qsortWrapSymId : SymId := 0
/-- Interned `SymId` assigned to `breakPatternsAtomId` in `qsortBody_hints.callees`. -/
@[expose] def breakPatternsSymId : SymId := 1
/-- Interned `SymId` assigned to `partialInsertionSortAtomId` in `qsortBody_hints.callees`. -/
@[expose] def partialInsertionSortSymId : SymId := 2

/-- Canonical L2 `V4Fn` for the `qsort` body with epilogue-entry block `260` patched to
    `Term.ret []` (definitionally equal to `BodyBridge.patchExitRet qsortBody_l2`). -/
@[expose] def qsortBodyFn : V4Fn :=
  { qsortBody_l2 with blocks := qsortBody_l2.blocks.mapIdx fun i b =>
      if i == 260 then { b with ops := [], term := .ret [] } else b }

/-- Environment context for the `qsort` body:
    - `symAddr`: `0 ↦ wrapAddr`, `1 ↦ bpAddr`, `2 ↦ pisAddr`
    - `calls`: `breakPatterns` at `(1, cc=2)` and `partialInsertionSort` at `(2, cc=3)` for any
      permutation `cur` of `rows` and any subrange `[a, b)`
    - `callsInd`: indirect comparator `cmpAddr` at `cc=1` for any permutation `cur` of `rows`
      and any indices `i, j`
    - `callConvs`: `qsortBodyCcTable` -/
@[expose] def qsortBodyEnvCtx {α : Type} (E : QsortElem α)
    (esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64)
    (cmpRes : SepProp) (rows : List α) : Arm64EnvCtx where
  symAddr
    | 0 => wrapAddr
    | 1 => bpAddr
    | 2 => pisAddr
    | _ => 0#64
  calls sym cc spec :=
    (sym = breakPatternsSymId ∧ cc = 2 ∧
      ∃ (cur : List α) (a b : Nat),
        cur.Perm rows ∧
        spec = breakPatternsV4Spec E esPtr (sp1 + 0xe0#64) wrapAddr cmpAddr .full cur a b) ∨
    (sym = partialInsertionSortSymId ∧ cc = 3 ∧
      ∃ (cur : List α) (a b : Nat),
        cur.Perm rows ∧
        spec = partialInsertionSortV4Spec E esPtr (sp1 + 0xe0#64) wrapAddr cmpAddr .full cmpRes cur a b)
  callsInd tgt cc spec :=
    tgt = cmpAddr ∧ cc = 1 ∧
      ∃ (cur : List α) (i j : Nat),
        cur.Perm rows ∧
        spec = qsortCmpV4Spec E esPtr .full cmpRes cur i j
  callConvs := qsortBodyCcTable

/-- Reducible `MidBlockCtx` for `qsortBodyFn` over `MidProg.empty` and `qsortBodyEnvCtx`,
    enabling all ProofLib V5 Tier 0 tactics (`prog_enter`, `prog_steps`, `prog_steps_block`,
    `prog_load`, `prog_store`, `prog_branch`, `v5_cfg_cases`, `v5_vcgen`, `ipm enter`). -/
abbrev qsortBodyMidCtx {α : Type} (E : QsortElem α)
    (onExit : ProcessOutcome → Prop)
    (esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64)
    (cmpRes : SepProp) (rows : List α)
    (cfg : Arm64CallCfg) (post : List Val → SepProp) : MidBlockCtx arm64V4Arch .erased where
  prog := MidProg.empty
  ext := qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows
  cfg := cfg
  onExit := fun o _ => onExit o
  fn := qsortBodyFn
  ab := fun _ => sp1
  post := post
  tailPost := post

/-- Reducible `wpBlockTerm` shorthand for any block of `qsortBodyFn`. -/
abbrev QsortWpBlk {α : Type} (E : QsortElem α)
    (onExit : ProcessOutcome → Prop)
    (esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64)
    (cmpRes : SepProp) (rows : List α)
    (cfg : Arm64CallCfg) (post : List Val → SepProp)
    (blk : BlockId) (args : List Val) : SepProp :=
  (qsortBodyMidCtx E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post).wpBlk blk args

/-- General block-level `midArch`-to-base architecture bridge (for any entry block `blkId`). -/
theorem wpBlockTerm_midArch_to_env {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (callRec : CallHandler Prop_) (ext envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hSym : A.symAddr ext = A.symAddr envCtx)
    (hCall : ∀ sym cc spec,
      (∀ vs, A.logic.Entails (spec.pre vs) (callRec sym cc vs (spec.post vs))) →
      A.hasCall envCtx sym cc spec)
    (hCallInd : ∀ tgt cc spec, A.hasCallInd ext tgt cc spec → A.hasCallInd envCtx tgt cc spec)
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockTerm (midArch A callRec) lm ext cfg fn ab post tailPost onExit blkId args)
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blkId args) :=
  wpFnTerm_midArch_to_env A lm callRec ext envCtx cfg { fn with entry := blkId } ab
    post tailPost onExit hSym hCall hCallInd args

/-- Bridge `wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext ...)` to
    `wpBlockTerm arm64V4Arch .erased envCtx` for any target `envCtx` admitting all
    `wpProgCall`-derived call specs. -/
theorem wpBlockTerm_arm64_of_progArch_empty_env
    {ext envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    (hSym : ext.symAddr = envCtx.symAddr)
    (hCall : ∀ sym cc spec,
      (∀ vs, spec.pre vs ⊢ wpProgCall arm64V4Arch .erased MidProg.empty ext cfg onExit sym cc vs (spec.post vs)) →
      envCtx.calls sym cc spec)
    (hCallInd : ∀ tgt cc spec, ext.callsInd tgt cc spec → envCtx.callsInd tgt cc spec)
    (blkId : BlockId) (args : List Val) :
    wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext cfg onExit) .erased ext cfg
      fn ab post tailPost onExit blkId args ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args :=
  wpBlockTerm_midArch_to_env arm64V4Arch .erased
    (wpProgCall arm64V4Arch .erased MidProg.empty ext cfg onExit)
    ext envCtx cfg fn ab post tailPost onExit hSym hCall hCallInd blkId args

/-- Bridge `wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext ...)` directly to
    `wpBlockTerm arm64V4Arch .erased (machEnvCtx onExit ctx ext stackOf flavor)` given
    `Arm64ExtSound`, connecting Tier 0 `QsortWpBlk` proofs to `BodyBridge` in one line. -/
theorem wpBlockTerm_arm64_of_progArch_empty
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {tp : BitVec 64} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    (hExt : Arm64ExtSound onExit ctx ext stackOf flavor)
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (blkId : BlockId) (args : List Val) :
    wpBlockTerm (progArch arm64V4Arch .erased MidProg.empty ext { tlsBase := tp } (fun o _ => onExit o))
      .erased ext { tlsBase := tp } fn ab post tailPost (fun o _ => onExit o) blkId args ⊢
    wpBlockTerm arm64V4Arch .erased (machEnvCtx onExit ctx ext stackOf flavor) { tlsBase := tp }
      fn ab post tailPost (fun o _ => onExit o) blkId args :=
  wpBlockTerm_arm64_of_progArch_empty_env
    (ext := ext) (envCtx := machEnvCtx onExit ctx ext stackOf flavor)
    (cfg := { tlsBase := tp }) (onExit := fun o _ => onExit o) rfl
    (fun sym cc spec hSpec vs =>
      Entails.trans (hSpec vs)
        (prog_link_sound (arm64ProgLinked_empty hExt) sym cc vs (spec.post vs)))
    (fun _ _ _ h => h) blkId args

/-- Discharge `Arm64ExtSound` for `qsortBodyEnvCtx` from the proven `breakPatterns` and
    `partialInsertionSort` `AbiCallOk` theorems. -/
theorem arm64ExtSound_qsortBodyEnvCtx {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows : List α} {cmpStack : Nat} {stackOf : SymId → Nat}
    (hStkBp : stackOf breakPatternsSymId = 16)
    (hStkPis : stackOf partialInsertionSortSymId = 128 + max 16 cmpStack)
    (hBp : ∀ (cur : List α) (a b : Nat), cur.Perm rows →
      AbiCallOk onExit bpAddr ctx
        (breakPatternsSpec E esPtr (sp1 + 0xe0#64) wrapAddr cmpAddr .full cur a b) .sysv)
    (hPis : ∀ (cur : List α) (a b : Nat), cur.Perm rows →
      AbiCallOk onExit pisAddr ctx
        (partialInsertionSortSpec E esPtr (sp1 + 0xe0#64) wrapAddr cmpAddr .full cmpRes cur a b cmpStack) .sysv) :
    Arm64ExtSound onExit ctx
      (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
      stackOf .sysv := by
  intro sym ccId cc sig spec hCall hCc hSig
  rcases hCall with ⟨rfl, rfl, cur, a, b, hPerm, rfl⟩ | ⟨rfl, rfl, cur, a, b, hPerm, rfl⟩
  · have hCcEq : cc = qsortBreakCc := by
      dsimp only [qsortBodyEnvCtx] at hCc
      have hL : qsortBodyCcTable.lookup 2 = some qsortBreakCc := rfl
      rw [hL] at hCc; exact Option.some.inj hCc.symm
    subst hCcEq
    rw [hStkBp] at hSig
    exact fnSpecAt_breakPatternsV4Spec E hSig (hBp cur a b hPerm)
  · have hCcEq : cc = qsortPisCc := by
      dsimp only [qsortBodyEnvCtx] at hCc
      have hL : qsortBodyCcTable.lookup 3 = some qsortPisCc := rfl
      rw [hL] at hCc; exact Option.some.inj hCc.symm
    subst hCcEq
    rw [hStkPis] at hSig
    exact fnSpecAt_partialInsertionSortV4Spec E hSig (hPis cur a b hPerm)

/-! ## 2. Pure & Separation-Logic Byte-Swap Prefix Invariant (`rowsBytesSwapPrefix`) -/

/-- Indexing into `E.rowsBytes cur` recovers byte `idx % E.elemSize` of element `idx / E.elemSize`. -/
theorem rowsBytes_getElem {α : Type} (E : QsortElem α) (cur : List α) {idx : Nat}
    (hidx : idx < (E.rowsBytes cur).length) :
    (E.rowsBytes cur)[idx]'hidx =
      (E.toBytes (cur[idx / E.elemSize]'(by
        rw [E.rowsBytes_length] at hidx
        exact (Nat.div_lt_iff_lt_mul E.elemSize_pos).mpr (by rw [Nat.mul_comm]; exact hidx))))[idx % E.elemSize]'(by
        rw [E.toBytes_len]; exact Nat.mod_lt _ E.elemSize_pos) := by
  induction cur generalizing idx with
  | nil => simp at hidx
  | cons r rs ih =>
    simp only [QsortElem.rowsBytes_cons]
    by_cases hlt : idx < E.elemSize
    · have hlt' : idx < (E.toBytes r).length := by rw [E.toBytes_len]; exact hlt
      rw [List.getElem_append_left hlt']
      have hdiv : idx / E.elemSize = 0 := Nat.div_eq_of_lt hlt
      have hmod : idx % E.elemSize = idx := Nat.mod_eq_of_lt hlt
      simp only [hdiv, hmod, List.getElem_cons_zero]
    · have hge : (E.toBytes r).length ≤ idx := by rw [E.toBytes_len]; omega
      rw [List.getElem_append_right hge]
      have hsub : idx - (E.toBytes r).length = idx - E.elemSize := by rw [E.toBytes_len]
      have hidx' : idx - E.elemSize < (E.rowsBytes rs).length := by
        simp only [QsortElem.rowsBytes_length, List.length_cons] at hidx ⊢
        rw [Nat.mul_succ] at hidx; omega
      have hstep := ih hidx'
      have hdiv : idx / E.elemSize = (idx - E.elemSize) / E.elemSize + 1 := by
        have hpos := E.elemSize_pos
        have h1 : idx = (idx - E.elemSize) + E.elemSize := by omega
        conv => lhs; rw [h1]
        exact Nat.add_div_right _ (by omega)
      have hmod : idx % E.elemSize = (idx - E.elemSize) % E.elemSize := by
        have hpos := E.elemSize_pos
        have h1 : idx = (idx - E.elemSize) + E.elemSize := by omega
        conv => lhs; rw [h1]
        exact Nat.add_mod_right _ _
      simp only [hsub, hstep, hdiv, hmod, List.getElem_cons_succ]

/-- Contiguous byte array of `cur` in which the first `k` bytes (`k ≤ E.elemSize`) of elements
    `i` and `j` have been swapped. Uniform for both `i ≠ j` and `i = j`. -/
@[expose] def rowsBytesSwapPrefix {α : Type} (E : QsortElem α)
    (cur : List α) (i j k : Nat) : List (BitVec 8) :=
  if hi : i < cur.length then
    if hj : j < cur.length then
      List.ofFn fun (idx : Fin (E.elemSize * cur.length)) =>
        let r := idx.val / E.elemSize
        let o := idx.val % E.elemSize
        have hr : r < cur.length :=
          (Nat.div_lt_iff_lt_mul E.elemSize_pos).mpr
            (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm E.elemSize cur.length))
        if o < k then
          if r = i then (E.toBytes (cur[j]'hj))[o]'(by rw [E.toBytes_len]; exact Nat.mod_lt _ E.elemSize_pos)
          else if r = j then (E.toBytes (cur[i]'hi))[o]'(by rw [E.toBytes_len]; exact Nat.mod_lt _ E.elemSize_pos)
          else (E.toBytes (cur[r]'hr))[o]'(by rw [E.toBytes_len]; exact Nat.mod_lt _ E.elemSize_pos)
        else
          (E.toBytes (cur[r]'hr))[o]'(by rw [E.toBytes_len]; exact Nat.mod_lt _ E.elemSize_pos)
    else E.rowsBytes cur
  else E.rowsBytes cur

@[simp] theorem rowsBytesSwapPrefix_length {α : Type} (E : QsortElem α)
    (cur : List α) (i j k : Nat) :
    (rowsBytesSwapPrefix E cur i j k).length = E.elemSize * cur.length := by
  unfold rowsBytesSwapPrefix
  split
  · split
    · exact List.length_ofFn
    · exact E.rowsBytes_length cur
  · exact E.rowsBytes_length cur

@[simp] theorem rowsBytesSwapPrefix_zero {α : Type} (E : QsortElem α)
    (cur : List α) (i j : Nat) :
    rowsBytesSwapPrefix E cur i j 0 = E.rowsBytes cur := by
  apply List.ext_getElem (by simp)
  intro idx h1 h2
  unfold rowsBytesSwapPrefix
  by_cases hi : i < cur.length
  · by_cases hj : j < cur.length
    · simp only [hi, hj, ↓reduceDIte, List.getElem_ofFn, Nat.not_lt_zero, ↓reduceIte]
      exact (rowsBytes_getElem E cur h2).symm
    · simp [hi, hj]
  · simp [hi]

theorem rowsBytesSwapPrefix_self {α : Type} (E : QsortElem α)
    (cur : List α) (i k : Nat) :
    rowsBytesSwapPrefix E cur i i k = E.rowsBytes cur := by
  apply List.ext_getElem (by simp)
  intro idx h1 h2
  unfold rowsBytesSwapPrefix
  by_cases hi : i < cur.length
  · simp only [hi, ↓reduceDIte, List.getElem_ofFn]
    rw [rowsBytes_getElem E cur h2]
    split
    · split
      · next hri => subst hri; rfl
      · rfl
    · rfl
  · simp [hi]

theorem rowsBytesSwapPrefix_full {α : Type} (E : QsortElem α)
    (cur : List α) (i j : Nat) :
    rowsBytesSwapPrefix E cur i j E.elemSize = E.rowsBytes (listSwap cur i j) := by
  apply List.ext_getElem (by simp)
  intro idx h1 h2
  rw [rowsBytes_getElem E (listSwap cur i j) h2]
  unfold rowsBytesSwapPrefix
  by_cases hi : i < cur.length
  · by_cases hj : j < cur.length
    · simp only [hi, hj, ↓reduceDIte, List.getElem_ofFn]
      have hmod : idx % E.elemSize < E.elemSize := Nat.mod_lt _ E.elemSize_pos
      simp only [hmod, ↓reduceIte]
      have hr : idx / E.elemSize < cur.length := by
        rw [E.rowsBytes_length, listSwap_length] at h2
        exact (Nat.div_lt_iff_lt_mul E.elemSize_pos).mpr (by rw [Nat.mul_comm]; exact h2)
      have hSw := listSwap_getElem cur hi hj hr
      have hBytes : ∀ (x y : α), x = y →
          (E.toBytes x)[idx % E.elemSize]'(by rw [E.toBytes_len]; exact hmod) =
            (E.toBytes y)[idx % E.elemSize]'(by rw [E.toBytes_len]; exact hmod) := by
        intro x y hxy; subst hxy; rfl
      by_cases hri : idx / E.elemSize = i
      · by_cases hrj : idx / E.elemSize = j
        · have hij : i = j := hri.symm.trans hrj
          subst hij
          simp only [hri, ↓reduceIte] at hSw ⊢
          exact hBytes _ _ hSw.symm
        · have hij : i ≠ j := hri ▸ hrj
          simp only [hri, hij, ↓reduceIte] at hSw ⊢
          exact hBytes _ _ hSw.symm
      · by_cases hrj : idx / E.elemSize = j
        · have hji : j ≠ i := hrj ▸ hri
          simp only [hrj, hji, ↓reduceIte] at hSw ⊢
          exact hBytes _ _ hSw.symm
        · simp only [hri, hrj, ↓reduceIte] at hSw ⊢
          exact hBytes _ _ hSw.symm
    · simp only [hi, hj, ↓reduceDIte]
      have hNo : listSwap cur i j = cur := by unfold listSwap; simp [hi, hj]
      simp only [hNo]
      exact rowsBytes_getElem E cur (by simpa [hNo] using h2)
  · simp only [hi, ↓reduceDIte]
    have hNo : listSwap cur i j = cur := by unfold listSwap; simp [hi]
    simp only [hNo]
    exact rowsBytes_getElem E cur (by simpa [hNo] using h2)

private theorem elem_mul_add_div {m i k : Nat} (hm : 0 < m) (hk : k < m) :
    (m * i + k) / m = i := by
  rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hk, Nat.add_zero]

private theorem elem_mul_add_mod {m i k : Nat} (hk : k < m) :
    (m * i + k) % m = k := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

theorem rowsBytesSwapPrefix_getElem_i {α : Type} (E : QsortElem α)
    (cur : List α) {i j k : Nat}
    (hi : i < cur.length) (hj : j < cur.length) (hk : k < E.elemSize)
    (hidx : E.elemSize * i + k < (rowsBytesSwapPrefix E cur i j k).length) :
    (rowsBytesSwapPrefix E cur i j k)[E.elemSize * i + k]'hidx =
      (E.toBytes (cur[i]'hi))[k]'(by rw [E.toBytes_len]; exact hk) := by
  unfold rowsBytesSwapPrefix
  simp only [hi, hj, ↓reduceDIte, List.getElem_ofFn,
    elem_mul_add_div E.elemSize_pos hk, elem_mul_add_mod hk, Nat.lt_irrefl, ↓reduceIte]

theorem rowsBytesSwapPrefix_getElem_j {α : Type} (E : QsortElem α)
    (cur : List α) {i j k : Nat}
    (hi : i < cur.length) (hj : j < cur.length) (hk : k < E.elemSize)
    (hidx : E.elemSize * j + k < (rowsBytesSwapPrefix E cur i j k).length) :
    (rowsBytesSwapPrefix E cur i j k)[E.elemSize * j + k]'hidx =
      (E.toBytes (cur[j]'hj))[k]'(by rw [E.toBytes_len]; exact hk) := by
  unfold rowsBytesSwapPrefix
  simp only [hi, hj, ↓reduceDIte, List.getElem_ofFn,
    elem_mul_add_div E.elemSize_pos hk, elem_mul_add_mod hk, Nat.lt_irrefl, ↓reduceIte]

private theorem elem_byte_off_lt {α : Type} (E : QsortElem α) {n i k : Nat}
    (hi : i < n) (hk : k < E.elemSize) : E.elemSize * i + k < E.elemSize * n := by
  have h1 : E.elemSize * (i + 1) ≤ E.elemSize * n := Nat.mul_le_mul_left _ hi
  rw [Nat.mul_succ] at h1; omega

/-- Writing the `k`-th bytes of elements `i` and `j` swapped (writing `i` then `j`) advances
    `rowsBytesSwapPrefix E cur i j k` to `k + 1`. Works uniformly for `i = j` and `i ≠ j`. -/
theorem rowsBytesSwapPrefix_step_ij {α : Type} (E : QsortElem α)
    (cur : List α) {i j k : Nat}
    (hi : i < cur.length) (hj : j < cur.length) (hk : k < E.elemSize) :
    let bs := rowsBytesSwapPrefix E cur i j k
    let offI := E.elemSize * i + k
    let offJ := E.elemSize * j + k
    have hI : offI < bs.length := by
      rw [rowsBytesSwapPrefix_length]; exact elem_byte_off_lt E hi hk
    have hJ : offJ < bs.length := by
      rw [rowsBytesSwapPrefix_length]; exact elem_byte_off_lt E hj hk
    (bs.set offI (bs[offJ]'hJ)).set offJ (bs[offI]'hI) =
      rowsBytesSwapPrefix E cur i j (k + 1) := by
  intro bs offI offJ hI hJ
  have hbI : bs[offI]'hI = (E.toBytes (cur[i]'hi))[k]'(by rw [E.toBytes_len]; exact hk) :=
    rowsBytesSwapPrefix_getElem_i E cur hi hj hk hI
  have hbJ : bs[offJ]'hJ = (E.toBytes (cur[j]'hj))[k]'(by rw [E.toBytes_len]; exact hk) :=
    rowsBytesSwapPrefix_getElem_j E cur hi hj hk hJ
  apply List.ext_getElem (by simp [bs])
  intro idx h1 h2
  have hdivMod : E.elemSize * (idx / E.elemSize) + idx % E.elemSize = idx := Nat.div_add_mod idx E.elemSize
  rw [List.getElem_set]
  by_cases hEqJ : offJ = idx
  · simp only [hEqJ, ↓reduceIte, hbI]
    unfold rowsBytesSwapPrefix
    simp only [hi, hj, ↓reduceDIte, List.getElem_ofFn]
    have hdiv : idx / E.elemSize = j := by rw [← hEqJ]; exact elem_mul_add_div E.elemSize_pos hk
    have hmod : idx % E.elemSize = k := by rw [← hEqJ]; exact elem_mul_add_mod hk
    simp only [hdiv, hmod, Nat.lt_succ_self, ↓reduceIte]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  · simp only [hEqJ, ↓reduceIte, List.getElem_set]
    by_cases hEqI : offI = idx
    · simp only [hEqI, ↓reduceIte, hbJ]
      unfold rowsBytesSwapPrefix
      simp only [hi, hj, ↓reduceDIte, List.getElem_ofFn]
      have hdiv : idx / E.elemSize = i := by rw [← hEqI]; exact elem_mul_add_div E.elemSize_pos hk
      have hmod : idx % E.elemSize = k := by rw [← hEqI]; exact elem_mul_add_mod hk
      simp only [hdiv, hmod, Nat.lt_succ_self, ↓reduceIte]
    · simp only [hEqI, ↓reduceIte]
      dsimp only [bs]
      unfold rowsBytesSwapPrefix
      simp only [hi, hj, ↓reduceDIte, List.getElem_ofFn]
      by_cases hoLt : idx % E.elemSize < k
      · have hoLt' : idx % E.elemSize < k + 1 := Nat.lt_succ_of_lt hoLt
        simp only [hoLt, hoLt', ↓reduceIte]
      · by_cases hoEq : idx % E.elemSize = k
        · have hrNeI : idx / E.elemSize ≠ i := by
            intro h; apply hEqI; dsimp only [offI]; rw [← h, ← hoEq, hdivMod]
          have hrNeJ : idx / E.elemSize ≠ j := by
            intro h; apply hEqJ; dsimp only [offJ]; rw [← h, ← hoEq, hdivMod]
          simp only [hoLt, show idx % E.elemSize < k + 1 by omega, hrNeI, hrNeJ, ↓reduceIte]
        · have hoNot' : ¬ (idx % E.elemSize < k + 1) := by omega
          simp only [hoLt, hoNot', ↓reduceIte]

/-- Writing the `k`-th bytes of elements `i` and `j` swapped (writing `j` then `i`) advances
    `rowsBytesSwapPrefix E cur i j k` to `k + 1`. Works uniformly for `i = j` and `i ≠ j`. -/
theorem rowsBytesSwapPrefix_step_ji {α : Type} (E : QsortElem α)
    (cur : List α) {i j k : Nat}
    (hi : i < cur.length) (hj : j < cur.length) (hk : k < E.elemSize) :
    let bs := rowsBytesSwapPrefix E cur i j k
    let offI := E.elemSize * i + k
    let offJ := E.elemSize * j + k
    have hI : offI < bs.length := by
      rw [rowsBytesSwapPrefix_length]; exact elem_byte_off_lt E hi hk
    have hJ : offJ < bs.length := by
      rw [rowsBytesSwapPrefix_length]; exact elem_byte_off_lt E hj hk
    (bs.set offJ (bs[offI]'hI)).set offI (bs[offJ]'hJ) =
      rowsBytesSwapPrefix E cur i j (k + 1) := by
  intro bs offI offJ hI hJ
  have hStep := rowsBytesSwapPrefix_step_ij E cur hi hj hk
  by_cases hEq : offI = offJ
  · have hEq' : i = j := by
      dsimp only [offI, offJ] at hEq
      have hMul : E.elemSize * i = E.elemSize * j := by omega
      exact Nat.eq_of_mul_eq_mul_left E.elemSize_pos hMul
    subst hEq'
    exact hStep
  · rw [List.set_comm _ _ (Ne.symm hEq)]
    exact hStep

/-- Byte-step equality for `ptsTo` after swapping byte `k` of elements `i` and `j`
    (writing `offI` then `offJ`). Uniform for `i = j` and `i ≠ j`. -/
theorem ptsTo_swap_byte_step {α : Type} (E : QsortElem α)
    (esPtr : BitVec 64) (cur : List α) {i j k : Nat}
    (hi : i < cur.length) (hj : j < cur.length) (hk : k < E.elemSize) :
    let bs := rowsBytesSwapPrefix E cur i j k
    let offI := E.elemSize * i + k
    let offJ := E.elemSize * j + k
    have hI : offI < bs.length := by
      rw [rowsBytesSwapPrefix_length]; exact elem_byte_off_lt E hi hk
    have hJ : offJ < bs.length := by
      rw [rowsBytesSwapPrefix_length]; exact elem_byte_off_lt E hj hk
    ptsTo esPtr .full ((bs.set offI (bs[offJ]'hJ)).set offJ (bs[offI]'hI)) =
      ptsTo esPtr .full (rowsBytesSwapPrefix E cur i j (k + 1)) := by
  intro bs offI offJ hI hJ
  rw [rowsBytesSwapPrefix_step_ij E cur hi hj hk]

/-- Symmetric byte-step equality for `ptsTo` (writing `offJ` then `offI`). -/
theorem ptsTo_swap_byte_step_ji {α : Type} (E : QsortElem α)
    (esPtr : BitVec 64) (cur : List α) {i j k : Nat}
    (hi : i < cur.length) (hj : j < cur.length) (hk : k < E.elemSize) :
    let bs := rowsBytesSwapPrefix E cur i j k
    let offI := E.elemSize * i + k
    let offJ := E.elemSize * j + k
    have hI : offI < bs.length := by
      rw [rowsBytesSwapPrefix_length]; exact elem_byte_off_lt E hi hk
    have hJ : offJ < bs.length := by
      rw [rowsBytesSwapPrefix_length]; exact elem_byte_off_lt E hj hk
    ptsTo esPtr .full ((bs.set offJ (bs[offI]'hI)).set offI (bs[offJ]'hJ)) =
      ptsTo esPtr .full (rowsBytesSwapPrefix E cur i j (k + 1)) := by
  intro bs offI offJ hI hJ
  rw [rowsBytesSwapPrefix_step_ji E cur hi hj hk]

/-- Single `Op.load .w8` step on `ptsTo esPtr .full bs` at offset `off < bs.length` in V5 `wpOps`,
    handling arbitrary frame `F` via `hPre`. -/
theorem wpOps_load_rows_u8 {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {esPtr : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {Pre F : SepProp}
    (hAddr : (envGet env addrVar).as64 = esPtr + BitVec.ofNat 64 off)
    (hLt : off < bs.length)
    (hPre : Pre ⊢ ptsTo esPtr .full bs ∗ F)
    (hCont : (ptsTo esPtr .full bs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        rest (.int .w8 (bs[off]'hLt) :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (.load .w8 addrVar :: rest) env k :=
  Entails.trans hPre
    (wpOps_load_slice_u8_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
      (envCtx := ext) (cfg := cfg) (ab := ab) (onExit := onExit)
      (addrVar := addrVar) (rest := rest) (env := env) (k := k)
      (base := esPtr) (dq := .full) (bs := bs) (off := off) (F := F) hAddr hLt hCont)

/-- Single `Op.store .w8` step on `ptsTo esPtr .full bs` at offset `off < bs.length` in V5 `wpOps`,
    handling arbitrary frame `F` via `hPre`. -/
theorem wpOps_store_rows_u8 {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {esPtr : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {b : BitVec 8} {Pre F : SepProp}
    (hAddr : (envGet env addrVar).as64 = esPtr + BitVec.ofNat 64 off)
    (hVal : Val.encodeLE .w8 (envGet env valVar) = [b])
    (hLt : off < bs.length)
    (hPre : Pre ⊢ ptsTo esPtr .full bs ∗ F)
    (hCont : (ptsTo esPtr .full (bs.set off b) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit rest env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (.store .w8 addrVar valVar :: rest) env k :=
  Entails.trans hPre
    (wpOps_store_slice_u8_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
      (envCtx := ext) (cfg := cfg) (ab := ab) (onExit := onExit)
      (addrVar := addrVar) (valVar := valVar) (rest := rest) (env := env) (k := k)
      (base := esPtr) (bs := bs) (off := off) (b := b) (F := F) hAddr hVal hLt hCont)

/-- Address normalization helper: `esPtr + ofNat 64 (s * i) + ofNat 64 k = esPtr + ofNat 64 (s * i + k)`. -/
theorem bv64_elem_byte_addr (esPtr : BitVec 64) (s i k : Nat) :
    esPtr + BitVec.ofNat 64 (s * i) + BitVec.ofNat 64 k =
      esPtr + BitVec.ofNat 64 (s * i + k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Bitvector shift helper for workstack indexing (`idx <<< 5 = ofNat 64 (32 * idx)`). -/
theorem bv64_shl5_eq_mul32 (n : Nat) :
    (BitVec.ofNat 64 n) <<< (5 : Nat) = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h32 : 2 ^ 5 = 32 := by decide
  rw [h32, Nat.mul_comm 32 n, Nat.mod_mul_mod]

/-! ## 3. Reusable Comparator (`callInd`) & Direct Subroutine Call Steppers -/

/-- One-step indirect comparator call helper for `Op.callInd tgtVar 1 argVars :: rest` in
    `progArch arm64V4Arch .erased MidProg.empty (qsortBodyEnvCtx ...)`. -/
theorem wpOps_qsortCmp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {tgtVar : VarId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {i j : Nat} {Pre F : SepProp}
    (hTgt : (envGet env tgtVar).as64 = cmpAddr)
    (hArgs : envGetList env argVars =
      [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
       .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j))])
    (hPerm : cur.Perm rows)
    (hi : i < cur.length) (hj : j < cur.length)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hPre : Pre ⊢ ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗ F)
    (hCont : ∀ ret : BitVec 64,
      (ret.truncate 32).slt 0#32 = E.lt (cur[i]'hi) (cur[j]'hj) →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗ F) ⊢
        wpOps (progArch arm64V4Arch .erased MidProg.empty
            (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
            cfg (fun o _ => onExit o))
          .erased (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
          cfg (fun _ => sp1) (fun o _ => onExit o) rest (.int .w64 ret :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty
        (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
        cfg (fun o _ => onExit o))
      .erased (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
      cfg (fun _ => sp1) (fun o _ => onExit o) (.callInd tgtVar 1 argVars :: rest) env k := by
  let ext := qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows
  have hCall : (progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o)).hasCallInd
      ext cmpAddr 1 (qsortCmpV4Spec E esPtr .full cmpRes cur i j) :=
    ⟨rfl, rfl, cur, i, j, hPerm, rfl⟩
  refine wpOps_callInd_erased_rule_args
    (A := progArch arm64V4Arch .erased MidProg.empty ext cfg (fun o _ => onExit o))
    ext cfg (fun _ => sp1) (fun o _ => onExit o) hTgt hArgs hCall (F := F) ?_ ?_
  · refine Entails.trans hPre ?_
    dsimp only [qsortCmpV4Spec]
    have hP : [Val.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
        Val.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j))] =
        [Val.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
         Val.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j))] ∧
        i < cur.length ∧ j < cur.length ∧ esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64 :=
      ⟨rfl, hi, hj, hbnd⟩
    refine Entails.trans (pure_sepConj_intro_left hP (Entails.refl _)) ?_
    change _ ⊢ (_ ∗ F)
    sep_perm
  · intro rets
    dsimp only [qsortCmpV4Spec]
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun ret => ?_)
    refine Entails.trans (Q := ⌜rets = [.int .w64 ret] ∧
        ∀ (hi' : i < cur.length) (hj' : j < cur.length),
          (ret.truncate 32).slt 0#32 = E.lt (cur[i]'hi') (cur[j]'hj')⌝ ∗
        (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗ F)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hRets, hSlt⟩ => ?_
    subst hRets
    exact hCont ret (hSlt hi hj)

/-- One-step direct call helper for `breakPatterns` (`sym = 1, cc = 2`) in `qsortBodyEnvCtx`. -/
theorem wpOps_qsortBreakPatterns {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {a b : Nat} {Pre F : SepProp}
    (hArgs : envGetList env argVars =
      [.int .w64 (BitVec.ofNat 64 a), .int .w64 (BitVec.ofNat 64 b), .int .w64 (sp1 + 0xe0#64)])
    (hPerm : cur.Perm rows)
    (hab : a ≤ b) (hb : b ≤ cur.length) (hlen : cur.length < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hPre : Pre ⊢ ptsTo esPtr .full (E.rowsBytes cur) ∗
      QsortCtxStructOwn (sp1 + 0xe0#64) esPtr wrapAddr cmpAddr E.elemSize .full ∗ F)
    (hCont : ∀ cur' : List α, SlicePerm cur cur' a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗
       QsortCtxStructOwn (sp1 + 0xe0#64) esPtr wrapAddr cmpAddr E.elemSize .full ∗ F) ⊢
        wpOps (progArch arm64V4Arch .erased MidProg.empty
            (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
            cfg (fun o _ => onExit o))
          .erased (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
          cfg (fun _ => sp1) (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty
        (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
        cfg (fun o _ => onExit o))
      .erased (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
      cfg (fun _ => sp1) (fun o _ => onExit o) (.call breakPatternsSymId 2 argVars :: rest) env k := by
  let ext := qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows
  have hExt : arm64V4Arch.hasCall ext breakPatternsSymId 2
      (breakPatternsV4Spec E esPtr (sp1 + 0xe0#64) wrapAddr cmpAddr .full cur a b) :=
    Or.inl ⟨rfl, rfl, cur, a, b, hPerm, rfl⟩
  refine wpProgOps_call_ext (A := arm64V4Arch) (lm := .erased) (P := MidProg.empty)
    (ext := ext) (cfg := cfg) (ab := fun _ => sp1) (onExit := fun o _ => onExit o)
    (F := F) rfl hExt ?_ ?_
  · refine Entails.trans hPre ?_
    dsimp only [breakPatternsV4Spec]
    rw [hArgs]
    have hP : [Val.int .w64 (BitVec.ofNat 64 a), Val.int .w64 (BitVec.ofNat 64 b),
        Val.int .w64 (sp1 + 0xe0#64)] =
        [Val.int .w64 (BitVec.ofNat 64 a), Val.int .w64 (BitVec.ofNat 64 b),
         Val.int .w64 (sp1 + 0xe0#64)] ∧
        a ≤ b ∧ b ≤ cur.length ∧ cur.length < 2 ^ 64 ∧
        esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64 :=
      ⟨rfl, hab, hb, hlen, hbnd⟩
    refine Entails.trans (pure_sepConj_intro_left hP (Entails.refl _)) ?_
    change _ ⊢ (_ ∗ F)
    sep_perm
  · intro rets
    dsimp only [breakPatternsV4Spec]
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun cur' => ?_)
    refine Entails.trans (Q := ⌜rets = [] ∧ SlicePerm cur cur' a b⌝ ∗
        (ptsTo esPtr .full (E.rowsBytes cur') ∗
         QsortCtxStructOwn (sp1 + 0xe0#64) esPtr wrapAddr cmpAddr E.elemSize .full ∗ F))
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hRets, hSp⟩ => ?_
    subst hRets
    exact hCont cur' hSp

/-- One-step direct call helper for `partialInsertionSort` (`sym = 2, cc = 3`) in `qsortBodyEnvCtx`. -/
theorem wpOps_qsortPartialInsertionSort {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {a b : Nat} {Pre F : SepProp}
    (hArgs : envGetList env argVars =
      [.int .w64 (BitVec.ofNat 64 a), .int .w64 (BitVec.ofNat 64 b), .int .w64 (sp1 + 0xe0#64)])
    (hPerm : cur.Perm rows)
    (hab : a ≤ b) (hb : b ≤ cur.length) (hlen : cur.length < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hPre : Pre ⊢ ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
      QsortCtxStructOwn (sp1 + 0xe0#64) esPtr wrapAddr cmpAddr E.elemSize .full ∗ F)
    (hCont : ∀ (ret : BitVec 64) (cur' : List α), SlicePerm cur cur' a b →
      ((ret.truncate 32 = 1#32 ∧ SortedRange E cur' a b) ∨ ret.truncate 32 = 0#32) →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       QsortCtxStructOwn (sp1 + 0xe0#64) esPtr wrapAddr cmpAddr E.elemSize .full ∗ F) ⊢
        wpOps (progArch arm64V4Arch .erased MidProg.empty
            (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
            cfg (fun o _ => onExit o))
          .erased (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
          cfg (fun _ => sp1) (fun o _ => onExit o) rest (.int .w64 ret :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased MidProg.empty
        (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
        cfg (fun o _ => onExit o))
      .erased (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
      cfg (fun _ => sp1) (fun o _ => onExit o) (.call partialInsertionSortSymId 3 argVars :: rest) env k := by
  let ext := qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows
  have hExt : arm64V4Arch.hasCall ext partialInsertionSortSymId 3
      (partialInsertionSortV4Spec E esPtr (sp1 + 0xe0#64) wrapAddr cmpAddr .full cmpRes cur a b) :=
    Or.inr ⟨rfl, rfl, cur, a, b, hPerm, rfl⟩
  refine wpProgOps_call_ext (A := arm64V4Arch) (lm := .erased) (P := MidProg.empty)
    (ext := ext) (cfg := cfg) (ab := fun _ => sp1) (onExit := fun o _ => onExit o)
    (F := F) rfl hExt ?_ ?_
  · refine Entails.trans hPre ?_
    dsimp only [partialInsertionSortV4Spec]
    rw [hArgs]
    have hP : [Val.int .w64 (BitVec.ofNat 64 a), Val.int .w64 (BitVec.ofNat 64 b),
        Val.int .w64 (sp1 + 0xe0#64)] =
        [Val.int .w64 (BitVec.ofNat 64 a), Val.int .w64 (BitVec.ofNat 64 b),
         Val.int .w64 (sp1 + 0xe0#64)] ∧
        a ≤ b ∧ b ≤ cur.length ∧ cur.length < 2 ^ 64 ∧
        esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64 :=
      ⟨rfl, hab, hb, hlen, hbnd⟩
    refine Entails.trans (pure_sepConj_intro_left hP (Entails.refl _)) ?_
    change _ ⊢ (_ ∗ F)
    sep_perm
  · intro rets
    dsimp only [partialInsertionSortV4Spec]
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun ret => ?_)
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun cur' => ?_)
    refine Entails.trans (Q := ⌜rets = [.int .w64 ret] ∧ SlicePerm cur cur' a b ∧
          ((ret.truncate 32 = 1#32 ∧ SortedRange E cur' a b) ∨ ret.truncate 32 = 0#32)⌝ ∗
        (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
         QsortCtxStructOwn (sp1 + 0xe0#64) esPtr wrapAddr cmpAddr E.elemSize .full ∗ F))
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hRets, hSp, hRet⟩ => ?_
    subst hRets
    exact hCont ret cur' hSp hRet

/-! ## 4. Workstack Push/Pop & Active/Const/Scratch Frame Helpers -/

/-- Exact decomposition of a single 32-byte `PdqFrameSlotOwn` into its 6 live fields plus 5B pad. -/
theorem pdqFrameSlotOwn_eq_fields (addr : BitVec 64) (f : PdqFrame) :
    PdqFrameSlotOwn addr f =
      (ptsToU64 addr .full (BitVec.ofNat 64 f.a) ∗
       ptsToU64 (addr + 8#64) .full (BitVec.ofNat 64 f.b) ∗
       ptsToU64 (addr + 16#64) .full (BitVec.ofNat 64 f.limit) ∗
       ptsTo (addr + 24#64) .full [if f.leftmost then 1#8 else 0#8] ∗
       ptsTo (addr + 25#64) .full [if f.wasBalanced then 1#8 else 0#8] ∗
       ptsTo (addr + 26#64) .full [if f.wasPartitioned then 1#8 else 0#8] ∗
       ptsToUninit (addr + 27#64) 5) := by
  unfold PdqFrameSlotOwn PdqFrame.headBytes ptsToU64
  have hTail : [if f.leftmost then 1#8 else 0#8,
      if f.wasBalanced then 1#8 else 0#8,
      if f.wasPartitioned then 1#8 else 0#8] =
      [if f.leftmost then 1#8 else 0#8] ++
      ([if f.wasBalanced then 1#8 else 0#8] ++
       [if f.wasPartitioned then 1#8 else 0#8]) := rfl
  rw [hTail, List.append_assoc, List.append_assoc]
  rw [ptsTo_append (by simp)]
  simp only [leBytes64_length]
  rw [ptsTo_append (by simp)]
  simp only [leBytes64_length, BitVec.add_assoc]
  rw [ptsTo_append (by simp)]
  simp only [leBytes64_length, BitVec.add_assoc]
  rw [ptsTo_append (by simp)]
  simp only [List.length_singleton, BitVec.add_assoc]
  rw [ptsTo_append (by simp)]
  simp only [List.length_singleton, BitVec.add_assoc]
  have h16 : (8#64 : BitVec 64) + 8#64 = 16#64 := rfl
  have h24 : (8#64 : BitVec 64) + 16#64 = 24#64 := rfl
  have h25 : (8#64 : BitVec 64) + (8#64 + (8#64 + 1#64)) = 25#64 := rfl
  have h26 : (8#64 : BitVec 64) + (8#64 + (8#64 + (1#64 + 1#64))) = 26#64 := rfl
  rw [h16, h24, h25, h26]
  simp only [sepConj_assoc]

/-- Split a 32-byte uninitialized slot into the 6 field slots + 5B trailing pad for a `PdqFrame`. -/
theorem ptsToUninit_32_split_pdqFields (addr : BitVec 64) :
    ptsToUninit addr 32 =
      (ptsToUninit addr 8 ∗
       ptsToUninit (addr + 8#64) 8 ∗
       ptsToUninit (addr + 16#64) 8 ∗
       ptsToUninit (addr + 24#64) 1 ∗
       ptsToUninit (addr + 25#64) 1 ∗
       ptsToUninit (addr + 26#64) 1 ∗
       ptsToUninit (addr + 27#64) 5) := by
  have h1 : (32 : Nat) = 8 + 24 := rfl
  have h2 : (24 : Nat) = 8 + 16 := rfl
  have h3 : (16 : Nat) = 8 + 8 := rfl
  have h4 : (8 : Nat) = 1 + 7 := rfl
  have h5 : (7 : Nat) = 1 + 6 := rfl
  have h6 : (6 : Nat) = 1 + 5 := rfl
  rw [h1, ptsToUninit_split addr 8 24 (by omega)]
  rw [h2, ptsToUninit_split (addr + 8#64) 8 16 (by omega)]
  rw [h3, ptsToUninit_split (addr + 8#64 + 8#64) 8 8 (by omega)]
  rw [h4, ptsToUninit_split (addr + 8#64 + 8#64 + 8#64) 1 7 (by omega)]
  rw [h5, ptsToUninit_split (addr + 8#64 + 8#64 + 8#64 + 1#64) 1 6 (by omega)]
  rw [h6, ptsToUninit_split (addr + 8#64 + 8#64 + 8#64 + 1#64 + 1#64) 1 5 (by omega)]
  simp only [BitVec.add_assoc]
  rfl

/-- Append law for `PdqFramesOwn`. -/
theorem pdqFramesOwn_append (base : BitVec 64) (xs ys : List PdqFrame) :
    PdqFramesOwn base (xs ++ ys) =
      (PdqFramesOwn base xs ∗ PdqFramesOwn (base + BitVec.ofNat 64 (32 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, PdqFramesOwn, List.length_nil, Nat.mul_zero,
      BitVec.add_zero, emp_sepConj]
  | cons f rest ih =>
    simp only [List.cons_append, PdqFramesOwn, List.length_cons]
    rw [ih (base + 32#64), sepConj_assoc]
    have hAddr : base + 32#64 + BitVec.ofNat 64 (32 * rest.length) =
        base + BitVec.ofNat 64 (32 * (rest.length + 1)) := by
      have h32 : (32#64 : BitVec 64) = BitVec.ofNat 64 32 := rfl
      rw [BitVec.add_assoc, h32, ← BitVec.ofNat_add]
      congr 2; omega
    rw [hAddr]

/-- Snoc law for `PdqFramesOwn`. -/
theorem pdqFramesOwn_snoc (base : BitVec 64) (xs : List PdqFrame) (f : PdqFrame) :
    PdqFramesOwn base (xs ++ [f]) =
      (PdqFramesOwn base xs ∗ PdqFrameSlotOwn (base + BitVec.ofNat 64 (32 * xs.length)) f) := by
  rw [pdqFramesOwn_append]
  simp only [PdqFramesOwn, sepConj_emp]

/-- Split the next free 32-byte slot `stk.length` (`stk.length < 64`) off `QsortWorkstackOwn`
    for writing a new `PdqFrame` field-by-field. -/
theorem qsortWorkstackOwn_push_split (sp1 : BitVec 64) (stk : List PdqFrame)
    (hLen : stk.length < 64) :
    let slot := sp1 + 0x100#64 + BitVec.ofNat 64 (32 * stk.length)
    QsortWorkstackOwn sp1 stk =
      (PdqFramesOwn (sp1 + 0x100#64) stk ∗
       (ptsToUninit slot 8 ∗
        ptsToUninit (slot + 8#64) 8 ∗
        ptsToUninit (slot + 16#64) 8 ∗
        ptsToUninit (slot + 24#64) 1 ∗
        ptsToUninit (slot + 25#64) 1 ∗
        ptsToUninit (slot + 26#64) 1 ∗
        ptsToUninit (slot + 27#64) 5) ∗
       ptsToUninit (sp1 + 0x100#64 + BitVec.ofNat 64 (32 * (stk.length + 1)))
         (32 * (64 - (stk.length + 1)))) := by
  intro slot
  unfold QsortWorkstackOwn
  have hRem : 32 * (64 - stk.length) = 32 + 32 * (64 - (stk.length + 1)) := by omega
  rw [hRem, ptsToUninit_split slot 32 (32 * (64 - (stk.length + 1))) (by omega)]
  rw [ptsToUninit_32_split_pdqFields slot]
  have hNext : slot + 32#64 = sp1 + 0x100#64 + BitVec.ofNat 64 (32 * (stk.length + 1)) := by
    dsimp only [slot]
    have h32 : (32#64 : BitVec 64) = BitVec.ofNat 64 32 := rfl
    rw [BitVec.add_assoc, h32, ← BitVec.ofNat_add]
    congr 2
  rw [hNext]

/-- Pack an initialized `PdqFrameSlotOwn` at `stk.length` back into `QsortWorkstackOwn sp1 (stk ++ [f])`. -/
theorem qsortWorkstackOwn_push_pack (sp1 : BitVec 64) (stk : List PdqFrame) (f : PdqFrame) :
    let slot := sp1 + 0x100#64 + BitVec.ofNat 64 (32 * stk.length)
    (PdqFramesOwn (sp1 + 0x100#64) stk ∗
     PdqFrameSlotOwn slot f ∗
     ptsToUninit (sp1 + 0x100#64 + BitVec.ofNat 64 (32 * (stk.length + 1)))
       (32 * (64 - (stk.length + 1)))) ⊢
      QsortWorkstackOwn sp1 (stk ++ [f]) := by
  intro slot
  unfold QsortWorkstackOwn
  simp only [List.length_append, List.length_singleton]
  rw [pdqFramesOwn_snoc]
  sep_perm

/-- Pack the 6 written fields + 5B trailing pad at `stk.length` directly into
    `QsortWorkstackOwn sp1 (stk ++ [f])`. -/
theorem qsortWorkstackOwn_push_pack_fields (sp1 : BitVec 64) (stk : List PdqFrame) (f : PdqFrame) :
    let slot := sp1 + 0x100#64 + BitVec.ofNat 64 (32 * stk.length)
    (PdqFramesOwn (sp1 + 0x100#64) stk ∗
     ptsToU64 slot .full (BitVec.ofNat 64 f.a) ∗
     ptsToU64 (slot + 8#64) .full (BitVec.ofNat 64 f.b) ∗
     ptsToU64 (slot + 16#64) .full (BitVec.ofNat 64 f.limit) ∗
     ptsTo (slot + 24#64) .full [if f.leftmost then 1#8 else 0#8] ∗
     ptsTo (slot + 25#64) .full [if f.wasBalanced then 1#8 else 0#8] ∗
     ptsTo (slot + 26#64) .full [if f.wasPartitioned then 1#8 else 0#8] ∗
     ptsToUninit (slot + 27#64) 5 ∗
     ptsToUninit (sp1 + 0x100#64 + BitVec.ofNat 64 (32 * (stk.length + 1)))
       (32 * (64 - (stk.length + 1)))) ⊢
      QsortWorkstackOwn sp1 (stk ++ [f]) := by
  intro slot
  refine Entails.trans ?_ (qsortWorkstackOwn_push_pack sp1 stk f)
  rw [pdqFrameSlotOwn_eq_fields slot f]
  sep_perm

/-- Extract the top frame `f` (`PdqFrameSlotOwn`) from `QsortWorkstackOwn sp1 (init ++ [f])`. -/
theorem qsortWorkstackOwn_pop_split (sp1 : BitVec 64) (init : List PdqFrame) (f : PdqFrame) :
    QsortWorkstackOwn sp1 (init ++ [f]) =
      (PdqFramesOwn (sp1 + 0x100#64) init ∗
       PdqFrameSlotOwn (sp1 + 0x100#64 + BitVec.ofNat 64 (32 * init.length)) f ∗
       ptsToUninit (sp1 + 0x100#64 + BitVec.ofNat 64 (32 * (init.length + 1)))
         (32 * (64 - (init.length + 1)))) := by
  unfold QsortWorkstackOwn
  simp only [List.length_append, List.length_singleton]
  rw [pdqFramesOwn_snoc, sepConj_assoc]

/-- Reclaim a popped top frame slot back into `|==> QsortWorkstackOwn sp1 init`. -/
theorem qsortWorkstackOwn_pop_reclaim (sp1 : BitVec 64) (init : List PdqFrame) (f : PdqFrame)
    (hLen : init.length < 64) :
    (PdqFramesOwn (sp1 + 0x100#64) init ∗
     PdqFrameSlotOwn (sp1 + 0x100#64 + BitVec.ofNat 64 (32 * init.length)) f ∗
     ptsToUninit (sp1 + 0x100#64 + BitVec.ofNat 64 (32 * (init.length + 1)))
       (32 * (64 - (init.length + 1)))) ⊢
      |==> QsortWorkstackOwn sp1 init := by
  unfold QsortWorkstackOwn
  let slot := sp1 + 0x100#64 + BitVec.ofNat 64 (32 * init.length)
  have hNext : slot + 32#64 = sp1 + 0x100#64 + BitVec.ofNat 64 (32 * (init.length + 1)) := by
    dsimp only [slot]
    have h32 : (32#64 : BitVec 64) = BitVec.ofNat 64 32 := rfl
    rw [BitVec.add_assoc, h32, ← BitVec.ofNat_add]
    congr 2
  have hRem : 32 * (64 - init.length) = 32 + 32 * (64 - (init.length + 1)) := by omega
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (pdqFrameSlot_bupd_uninit slot f))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) ?_
  refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
  refine sepConj_mono_right _ ?_
  rw [← hNext, hRem]
  exact Entails.of_eq (ptsToUninit_split slot 32 (32 * (64 - (init.length + 1))) (by omega)).symm

/-- Pop top frame `f` from `QsortWorkstackOwn sp1 (init ++ [f])` with a wand to reclaim it. -/
theorem qsortWorkstackOwn_pop (sp1 : BitVec 64) (init : List PdqFrame) (f : PdqFrame)
    (hLen : init.length < 64) :
    let slot := sp1 + 0x100#64 + BitVec.ofNat 64 (32 * init.length)
    QsortWorkstackOwn sp1 (init ++ [f]) ⊢
      PdqFrameSlotOwn slot f ∗ (PdqFrameSlotOwn slot f -∗ |==> QsortWorkstackOwn sp1 init) := by
  intro slot
  rw [qsortWorkstackOwn_pop_split]
  refine Entails.trans (Q := PdqFrameSlotOwn slot f ∗
      (PdqFramesOwn (sp1 + 0x100#64) init ∗
       ptsToUninit (sp1 + 0x100#64 + BitVec.ofNat 64 (32 * (init.length + 1)))
         (32 * (64 - (init.length + 1))))) (by sep_perm) ?_
  refine sepConj_mono_right _ (sepImp_intro ?_)
  exact Entails.trans (by sep_perm) (qsortWorkstackOwn_pop_reclaim sp1 init f hLen)

/-- Unfold `QsortConstOwn` into its three scalar `ptsToU64` slots (`0x88, 0x98, 0xd0`) plus
    `QsortCtxStructOwn (sp1 + 0xe0#64)`. -/
theorem qsortConstOwn_eq (sp1 esPtr wrapAddr cmpAddr : BitVec 64) (elemSize : Nat) :
    QsortConstOwn sp1 esPtr wrapAddr cmpAddr elemSize =
      (ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 elemSize) ∗
       ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
       ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
       QsortCtxStructOwn (sp1 + 0xe0#64) esPtr wrapAddr cmpAddr elemSize .full) := rfl

/-- Unfold `QsortConstOwn` fully into all seven `ptsToU64` slots (`0x88, 0x98, 0xd0, 0xe0..0xf8`). -/
theorem qsortConstOwn_eq_slots (sp1 esPtr wrapAddr cmpAddr : BitVec 64) (elemSize : Nat) :
    QsortConstOwn sp1 esPtr wrapAddr cmpAddr elemSize =
      (ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 elemSize) ∗
       ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
       ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
       ptsToU64 (sp1 + 0xe0#64) .full esPtr ∗
       ptsToU64 (sp1 + 0xe8#64) .full (BitVec.ofNat 64 elemSize) ∗
       ptsToU64 (sp1 + 0xf0#64) .full wrapAddr ∗
       ptsToU64 (sp1 + 0xf8#64) .full cmpAddr) := by
  unfold QsortConstOwn QsortCtxStructOwn
  simp only [BitVec.add_assoc]
  rfl

/-- Unfold `QsortActiveOwn` into its active loop-state slots (`0x6c, 0x70, 0x80, 0xb8, 0xbc`). -/
theorem qsortActiveOwn_eq (sp1 : BitVec 64) (limit stkLen : Nat) (leftmost wasBal : Bool) :
    QsortActiveOwn sp1 limit stkLen leftmost wasBal =
      (ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
       ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
       ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 limit) ∗
       ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
       ptsToUninit (sp1 + 0xbc#64) 4) := rfl

/-- Unfold `QsortScratchOwn` into its seven contiguous uninit regions. -/
theorem qsortScratchOwn_eq (sp1 : BitVec 64) :
    QsortScratchOwn sp1 =
      (ptsToUninit (sp1 + 0x60#64) 12 ∗
       ptsToUninit (sp1 + 0x78#64) 8 ∗
       ptsToUninit (sp1 + 0x90#64) 8 ∗
       ptsToUninit (sp1 + 0xa0#64) 24 ∗
       ptsToUninit (sp1 + 0xc0#64) 16 ∗
       ptsToUninit (sp1 + 0xd8#64) 8 ∗
       ptsToUninit (sp1 + 0x900#64) 256) := rfl

/-- Split the 24-byte scratch slot `sp1 + 0xa0` into three 8-byte slots (`0xa0, 0xa8, 0xb0`). -/
theorem ptsToUninit_a0_split (sp1 : BitVec 64) :
    ptsToUninit (sp1 + 0xa0#64) 24 =
      (ptsToUninit (sp1 + 0xa0#64) 8 ∗
       ptsToUninit (sp1 + 0xa8#64) 8 ∗
       ptsToUninit (sp1 + 0xb0#64) 8) := by
  have h1 : (24 : Nat) = 8 + 16 := rfl
  have h2 : (16 : Nat) = 8 + 8 := rfl
  rw [h1, ptsToUninit_split (sp1 + 0xa0#64) 8 16 (by omega)]
  rw [h2, ptsToUninit_split (sp1 + 0xa0#64 + 8#64) 8 8 (by omega)]
  simp only [BitVec.add_assoc]; rfl

/-- Split the 16-byte scratch slot `sp1 + 0xc0` into two 8-byte slots (`0xc0, 0xc8`). -/
theorem ptsToUninit_c0_split (sp1 : BitVec 64) :
    ptsToUninit (sp1 + 0xc0#64) 16 =
      (ptsToUninit (sp1 + 0xc0#64) 8 ∗ ptsToUninit (sp1 + 0xc8#64) 8) := by
  have h1 : (16 : Nat) = 8 + 8 := rfl
  rw [h1, ptsToUninit_split (sp1 + 0xc0#64) 8 8 (by omega)]
  simp only [BitVec.add_assoc]; rfl

/-- Split the 256-byte BlockQuicksort scratch region `sp1 + 0x900` into two 64-byte offset buffers
    (`0x900`, `0x940`) plus the trailing 128-byte pad (`0x980`) or four 64-byte blocks. -/
theorem ptsToUninit_900_split_64 (sp1 : BitVec 64) :
    ptsToUninit (sp1 + 0x900#64) 256 =
      (ptsToUninit (sp1 + 0x900#64) 64 ∗
       ptsToUninit (sp1 + 0x940#64) 64 ∗
       ptsToUninit (sp1 + 0x980#64) 64 ∗
       ptsToUninit (sp1 + 0x9c0#64) 64) := by
  have h1 : (256 : Nat) = 64 + 192 := rfl
  have h2 : (192 : Nat) = 64 + 128 := rfl
  have h3 : (128 : Nat) = 64 + 64 := rfl
  rw [h1, ptsToUninit_split (sp1 + 0x900#64) 64 192 (by omega)]
  rw [h2, ptsToUninit_split (sp1 + 0x900#64 + 64#64) 64 128 (by omega)]
  rw [h3, ptsToUninit_split (sp1 + 0x900#64 + 64#64 + 64#64) 64 64 (by omega)]
  simp only [BitVec.add_assoc]; rfl

/-- For every body block `k < 260`, `qsortBodyFn.blocks[k]?` agrees with `qsortBody_l2.blocks[k]?`. -/
theorem qsortBodyFn_block_lt {k : Nat} (hk : k < 260) :
    qsortBodyFn.blocks[k]? = qsortBody_l2.blocks[k]? := by
  unfold qsortBodyFn
  dsimp only
  rw [List.getElem?_mapIdx]
  cases qsortBody_l2.blocks[k]? with
  | none => rfl
  | some b =>
    have hne : (k == 260) = false := beq_false_of_ne (Nat.ne_of_lt hk)
    simp [hne]

/-- Direct block-260 lookup on `qsortBodyFn` (avoiding `List.mapIdx` reduction overhead). -/
theorem qsortBodyFn_block_260 :
    qsortBodyFn.blocks[260]? = some { params := [], ops := [], term := .ret [] } := by
  decide +kernel

/-- Direct exit-block (`260`) discharge for `QsortWpBlk`: `post [] ⊢ QsortWpBlk ... 260 []`. -/
theorem qsortWpBlk_exit {α : Type} (E : QsortElem α)
    (onExit : ProcessOutcome → Prop)
    (esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64)
    (cmpRes : SepProp) (rows : List α)
    (cfg : Arm64CallCfg) (post : List Val → SepProp) :
    post [] ⊢ QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 260 [] := by
  dsimp only [QsortWpBlk, qsortBodyMidCtx, MidBlockCtx.wpBlk]
  refine wpBlockTerm_enter_erased_eq
    (A := progArch arm64V4Arch .erased MidProg.empty
      (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
      cfg (fun o _ => onExit o))
    qsortBodyFn_block_260 rfl ?_
  prog_steps
  exact Entails.refl _

end

/-! ## 5. V5 Tier 0 Tactic Smoke Test (`QsortWpBlk` + `prog_enter` / `prog_steps`) -/

set_option maxRecDepth 2048 in
private theorem qsortWpBlk_exit_smoke {α : Type} (E : QsortElem α)
    (onExit : ProcessOutcome → Prop)
    (esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64)
    (cmpRes : SepProp) (rows : List α)
    (cfg : Arm64CallCfg) (post : List Val → SepProp) :
    post [] ⊢ QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 260 [] := by
  prog_enter
  prog_steps
  exact Entails.refl _

end VerifiedLibraries.Musl
