/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Qsort.Swap
import VerifiedLibraries.Musl.Proofs.Qsort.NintherSort3
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics

/-!
# Region 5 (`B18..B107`): Ninther Pivot Selection, Reverse Check & Reversal (`Ninther.lean`)

ProofLib V5 Tier 0 (`MidProg`) continuation-passing verification of Region 5 of `qsortBodyFn`
(blocks `18..107`, 382 AArch64 instructions):

- `qsort_breakPatterns_step_wp`: block `75 → 18` (`breakPatterns` call + `limit` decrement).
- `qsort_ninther_wp`: block `18 → {108, 187}` (median-of-3 / ninther pivot selection,
  reverse-sorted check & in-place reversal `B96..B100`, and dispatch to `B108`
  [`partitionLeft`/`partitionBlock` guard] or `B187` [`partialInsertionSort` fast path]),
  preserving `SlicePerm cur cur' a b`, `QsortConstOwn`, active slots, and reclaiming all
  internal scratch slots (`0x60` 8B, `0xa0` 8B, `0xa8` 8B, `0xc0` 16B) back to `ptsToUninit`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Generated.QsortBodyV4

/-! ### Local Stepping Macros (Mirroring `NintherSort3`) -/

local macro "qsort_enter" : tactic =>
  `(tactic| (refine qsortWpBlk_enter _ (by decide) rfl rfl ?_; dsimp only [V4Block.ops, V4Block.term]))

local macro "qsort_steps" : tactic =>
  `(tactic| (repeat (first | prog_pure | prog_load | prog_store)))

local macro "qsort_br_step" : tactic =>
  `(tactic| (
    refine qsort_br rfl ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]))

local macro "qsort_cond_false" h:term : tactic =>
  `(tactic| (
    refine qsort_condBr_false ($h) rfl ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]))

local macro "qsort_cond_true" h:term : tactic =>
  `(tactic| (
    refine qsort_condBr_true ($h) rfl ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]))

local macro "qsort_cond_split" : tactic =>
  `(tactic| (
    refine qsort_condBr_split rfl rfl rfl (fun _ => ?_) (fun _ => ?_) <;>
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]))

local macro "qsort_swap_step_a" "(" E:term "," esPtr:term "," cur:term "," i:term "," j:term ","
    hi:term "," hj:term "," r:term "," ih:term "," hCont:term ")" : tactic =>
  `(tactic| (
    let k := ($E).elemSize - ($r + 1)
    have hk : k < ($E).elemSize := by omega
    have hOffJ : ($E).elemSize * ($j) + k < (rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k).length := by
      rw [rowsBytesSwapPrefix_length]; exact elem_byte_off_lt ($hj) hk
    have hOffI : ($E).elemSize * ($i) + k < (rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k).length := by
      rw [rowsBytesSwapPrefix_length]; exact elem_byte_off_lt ($hi) hk
    qsort_enter
    refine wpOps_load_rows_u8 (esPtr := $esPtr) (bs := rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)
      (off := ($E).elemSize * ($j) + k) rfl hOffJ (by sep_perm) ?_
    refine wpOps_load_rows_u8 (esPtr := $esPtr) (bs := rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)
      (off := ($E).elemSize * ($i) + k) rfl hOffI (by sep_perm) ?_
    prog_pure_n 4
    refine wpOps_store_rows_u8 (esPtr := $esPtr) (bs := rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)
      (off := ($E).elemSize * ($i) + k)
      (b := (rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)[($E).elemSize * ($j) + k]'hOffJ)
      rfl rfl hOffI (by sep_perm) ?_
    prog_pure_n 2
    have hOffJ' : ($E).elemSize * ($j) + k <
        ((rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k).set (($E).elemSize * ($i) + k)
          ((rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)[($E).elemSize * ($j) + k]'hOffJ)).length := by
      simpa using hOffJ
    refine wpOps_store_rows_u8 (esPtr := $esPtr)
      (bs := (rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k).set (($E).elemSize * ($i) + k)
        ((rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)[($E).elemSize * ($j) + k]'hOffJ))
      (off := ($E).elemSize * ($j) + k)
      (b := (rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)[($E).elemSize * ($i) + k]'hOffI)
      rfl rfl hOffJ' (by sep_perm) ?_
    rw [ptsTo_swap_byte_step ($E) ($esPtr) ($cur) ($hi) ($hj) hk]
    prog_pure_n 1
    have hSub : BitVec.ofNat 64 ($r + 1) - 1#64 = BitVec.ofNat 64 ($r) :=
      bv64_ofNat_sub_one (by omega) (by omega)
    rw [hSub]
    by_cases hr0 : ($r) = 0
    · have hk1 : k + 1 = ($E).elemSize := by omega
      rw [hk1, rowsBytesSwapPrefix_full]
      exact qsort_condBr_false (by simp [envGet, Val.asBool, hr0]) rfl ($hCont)
    · have hk1 : k + 1 = ($E).elemSize - ($r) := by omega
      have hne : BitVec.ofNat 64 ($r + 1) ≠ 1#64 := by
        intro heq
        have h0 := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, show ($r) + 1 < 2 ^ 64 by omega, Nat.mod_eq_of_lt] at h0
        omega
      refine qsort_condBr_true (by simp [envGet, Val.asBool, hne]) rfl ?_
      rw [bv64_elem_addr_step, bv64_elem_addr_step, hk1]
      exact ($ih) (by omega) (by omega)))

local macro "qsort_swap_step_b" "(" E:term "," esPtr:term "," cur:term "," i:term "," j:term ","
    hi:term "," hj:term "," r:term "," ih:term "," hCont:term ")" : tactic =>
  `(tactic| (
    let k := ($E).elemSize - ($r + 1)
    have hk : k < ($E).elemSize := by omega
    have hOffJ : ($E).elemSize * ($j) + k < (rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k).length := by
      rw [rowsBytesSwapPrefix_length]; exact elem_byte_off_lt ($hj) hk
    have hOffI : ($E).elemSize * ($i) + k < (rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k).length := by
      rw [rowsBytesSwapPrefix_length]; exact elem_byte_off_lt ($hi) hk
    qsort_enter
    prog_pure_n 1
    refine wpOps_load_rows_u8 (esPtr := $esPtr) (bs := rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)
      (off := ($E).elemSize * ($j) + k)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD, Val.as64]; exact bv64_elem_byte_addr _ _ _ _)
      hOffJ (by sep_perm) ?_
    prog_pure_n 1
    refine wpOps_load_rows_u8 (esPtr := $esPtr) (bs := rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)
      (off := ($E).elemSize * ($i) + k)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD, Val.as64]; exact bv64_elem_byte_addr _ _ _ _)
      hOffI (by sep_perm) ?_
    prog_pure_n 1
    refine wpOps_store_rows_u8 (esPtr := $esPtr) (bs := rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)
      (off := ($E).elemSize * ($i) + k)
      (b := (rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)[($E).elemSize * ($j) + k]'hOffJ)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD, Val.as64]; exact bv64_elem_byte_addr _ _ _ _)
      rfl hOffI (by sep_perm) ?_
    prog_pure_n 1
    have hOffJ' : ($E).elemSize * ($j) + k <
        ((rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k).set (($E).elemSize * ($i) + k)
          ((rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)[($E).elemSize * ($j) + k]'hOffJ)).length := by
      simpa using hOffJ
    refine wpOps_store_rows_u8 (esPtr := $esPtr)
      (bs := (rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k).set (($E).elemSize * ($i) + k)
        ((rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)[($E).elemSize * ($j) + k]'hOffJ))
      (off := ($E).elemSize * ($j) + k)
      (b := (rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)[($E).elemSize * ($i) + k]'hOffI)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD, Val.as64]; exact bv64_elem_byte_addr _ _ _ _)
      rfl hOffJ' (by sep_perm) ?_
    rw [ptsTo_swap_byte_step ($E) ($esPtr) ($cur) ($hi) ($hj) hk]
    prog_pure_n 3
    rw [bv64_ofNat_add_one]
    by_cases hr0 : ($r) = 0
    · have hk1' : k + 1 = ($E).elemSize := by omega
      rw [hk1', rowsBytesSwapPrefix_full]
      exact qsort_condBr_false
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool];
            exact bne_self_eq_false _) rfl ($hCont)
    · have hk1 : ($E).elemSize - ($r + 1) + 1 = ($E).elemSize - ($r) := by omega
      have hne : BitVec.ofNat 64 ($E).elemSize ≠ BitVec.ofNat 64 (($E).elemSize - ($r)) := by
        intro heq
        have h0 := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, show ($E).elemSize < 2 ^ 64 by omega,
          show ($E).elemSize - ($r) < 2 ^ 64 by omega, Nat.mod_eq_of_lt] at h0
        omega
      qsort_cond_true
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD, Val.asBool];
            rw [hk1]; exact bne_iff_ne.mpr hne)
      rw [hk1]
      exact ($ih) (by omega) (by omega)))

/-! ### `|==>` Absorption at Exit Blocks `108` (`Op.store`) and `187` (`Op.call`) -/

private theorem ptsTo_encodeLE_w64 (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsTo addr dq (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 addr dq v := rfl

private theorem qsort_bupd_frame {P Q R G : SepProp}
    (hUpd : P ⊢ |==> Q) (hCont : (Q ∗ R) ⊢ G) (hElim : (|==> G) ⊢ G) :
    (P ∗ R) ⊢ G :=
  Entails.trans (sepConj_mono hUpd (Entails.refl R))
    (Entails.trans (bupd_frame_r Q R) (Entails.trans (bupd_mono hCont) hElim))

private theorem qsortWpBlk_bupd_of_block {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {blkId : BlockId} {args : List Val} {blk : V4Block}
    (hk : blkId < 260) (hBlk : qsortBody_l2.blocks[blkId]? = some blk)
    (hElim : @AtomSep.IPM.ElimBupd SepProp
      (progArch arm64V4Arch .erased MidProg.empty
        (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) cfg
        (fun o _ => onExit o)).logic
      (wpOps (progArch arm64V4Arch .erased MidProg.empty
        (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) cfg
        (fun o _ => onExit o)) .erased
        (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) cfg
        (fun _ => sp1) (fun o _ => onExit o) blk.ops args.reverse
        (fun env' => wpTerm (progArch arm64V4Arch .erased MidProg.empty
          (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) cfg
          (fun o _ => onExit o)) .erased
          (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) blkId
          (QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post)
          post post blk.term env'))) :
    (|==> QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
      blkId args) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        blkId args := by
  have hStep : QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
      blkId args =
      wpOps (progArch arm64V4Arch .erased MidProg.empty
        (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) cfg
        (fun o _ => onExit o)) .erased
        (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) cfg
        (fun _ => sp1) (fun o _ => onExit o) blk.ops args.reverse
        (fun env' => wpTerm (progArch arm64V4Arch .erased MidProg.empty
          (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) cfg
          (fun o _ => onExit o)) .erased
          (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) blkId
          (QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post)
          post post blk.term env') := by
    have hEq := ProofLib.V4.wpBlockTerm_eq_step
      (A := progArch arm64V4Arch .erased MidProg.empty
        (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) cfg
        (fun o _ => onExit o))
      .erased (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
      cfg qsortBodyFn (fun _ => sp1) post post (fun o _ => onExit o) blkId args
    refine hEq.trans ?_
    simp only [wpBlockStep, (qsortBodyFn_block_lt hk).trans hBlk]
    change emp ∗ _ = _
    exact emp_sepConj _
  rw [hStep]
  exact hElim.elim_bupd

private theorem qsortWpBlk_108_bupd {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {args : List Val} :
    (|==> QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
      108 args) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        108 args :=
  qsortWpBlk_bupd_of_block E (blkId := 108) (by decide) rfl
    (by
      dsimp only [V4Block.ops]
      exact ProofLib.Core.V5.instElimBupdWpOpsPure _ _ _ _ _ _ _ _ _ _
        (hRest := ProofLib.Core.V5.instElimBupdWpOpsPure _ _ _ _ _ _ _ _ _ _
          (hRest := ProofLib.Core.V5.instElimBupdWpOpsPure _ _ _ _ _ _ _ _ _ _
            (hRest := ProofLib.Core.V5.instElimBupdWpOpsPure _ _ _ _ _ _ _ _ _ _
              (hRest := ProofLib.Core.V5.instElimBupdWpOpsStore _ _ _ _ _ _ _ _ _ _ _)))))

private theorem qsortWpBlk_187_bupd {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {args : List Val} :
    (|==> QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
      187 args) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        187 args :=
  qsortWpBlk_bupd_of_block E (blkId := 187) (by decide) rfl
    (by
      dsimp only [V4Block.ops]
      exact ProofLib.Core.V5.instElimBupdWpOpsPure _ _ _ _ _ _ _ _ _ _
        (hRest := ProofLib.Core.V5.instElimBupdWpOpsPure _ _ _ _ _ _ _ _ _ _
          (hRest := ProofLib.Core.V5.instElimBupdWpOpsPure _ _ _ _ _ _ _ _ _ _
            (hRest := ProofLib.Core.V5.instElimBupdWpOpsPure _ _ _ _ _ _ _ _ _ _
              (hRest := ProofLib.Core.V5.instElimBupdWpOpsPure _ _ _ _ _ _ _ _ _ _
                (hRest := ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall
                  _ _ _ _ _ _ _ _ _ _ _))))))

private theorem qsort_reclaim_ninther_scratch (sp1 vA0 vA8 vC0 vC8 : BitVec 64) :
    (ptsToU64 (sp1 + 0xa0#64) .full vA0 ∗
     ptsToU64 (sp1 + 0xa8#64) .full vA8 ∗
     ptsToU64 (sp1 + 0xc0#64) .full vC0 ∗
     ptsToU64 (sp1 + 0xc8#64) .full vC8) ⊢
      |==> (ptsToUninit (sp1 + 0xa0#64) 8 ∗
            ptsToUninit (sp1 + 0xa8#64) 8 ∗
            ptsToUninit (sp1 + 0xc0#64) 16) := by
  rw [ptsToUninit_c0_split sp1]
  have h1 := ptsToU64_bupd_uninit (sp1 + 0xa0#64) vA0
  have h2 := ptsToU64_bupd_uninit (sp1 + 0xa8#64) vA8
  have h3 := ptsToU64_bupd_uninit (sp1 + 0xc0#64) vC0
  have h4 := ptsToU64_bupd_uninit (sp1 + 0xc8#64) vC8
  have h12 := bupd_sep_pair h1 h2
  have h34 := bupd_sep_pair h3 h4
  have hAll := bupd_sep_pair h12 h34
  refine Entails.trans (by sep_perm) (Entails.trans hAll (bupd_mono (by sep_perm)))

/-! ### Stage 3 (`B54..B84`): `sort3(i₃ - 1, i₃, i₃ + 1)` & Final `sort3` Entry (`B61 → B85`) -/

private theorem qsort_ninther_b57_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b i j : Nat} {v1 v2 v3 v4 v5 v6 v7 v8 : BitVec 64}
    (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hi : i < cur.length) (hj : j < cur.length)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hCont :
      (ptsTo esPtr .full (E.rowsBytes (listSwap cur i j)) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          58 [.int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
              .int .w64 v5, .int .w64 v6, .int .w64 v7, .int .w64 v8]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        57 [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
            .int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
            .int .w64 v5, .int .w64 v6, .int .w64 v7, .int .w64 v8] := by
  have hsLt : E.elemSize < 2 ^ 64 := ninther_elemSize_lt_pow64 E hLen25 hb hbnd
  have hLoop : ∀ (rem : Nat), 1 ≤ rem → rem ≤ E.elemSize →
      let k := E.elemSize - rem
      (ptsTo esPtr .full (rowsBytesSwapPrefix E cur i j k) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          57 [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i + k)),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j + k)),
              .int .w64 (BitVec.ofNat 64 rem),
              .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
              .int .w64 v5, .int .w64 v6, .int .w64 v7, .int .w64 v8] := by
    intro rem; induction rem with
    | zero => intro h1; omega
    | succ r ih => intro _ hle; dsimp only; qsort_swap_step_a (E, esPtr, cur, i, j, hi, hj, r, ih, hCont)
  simpa only [Nat.sub_self, Nat.add_zero, rowsBytesSwapPrefix_zero] using
    hLoop E.elemSize E.elemSize_pos (Nat.le_refl _)

private theorem qsort_ninther_b67_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b i j : Nat} {v1 v2 v3 v4 v5 v6 v7 v8 : BitVec 64}
    (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hi : i < cur.length) (hj : j < cur.length)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hCont :
      (ptsTo esPtr .full (E.rowsBytes (listSwap cur i j)) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          68 [.int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
              .int .w64 v5, .int .w64 v6, .int .w64 v7, .int .w64 v8]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        67 [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
            .int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
            .int .w64 v5, .int .w64 v6, .int .w64 v7, .int .w64 v8,
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i))] := by
  have hsLt : E.elemSize < 2 ^ 64 := ninther_elemSize_lt_pow64 E hLen25 hb hbnd
  have hLoop : ∀ (rem : Nat), 1 ≤ rem → rem ≤ E.elemSize →
      let k := E.elemSize - rem
      (ptsTo esPtr .full (rowsBytesSwapPrefix E cur i j k) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          67 [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j + k)),
              .int .w64 (BitVec.ofNat 64 rem),
              .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
              .int .w64 v5, .int .w64 v6, .int .w64 v7, .int .w64 v8,
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i + k))] := by
    intro rem; induction rem with
    | zero => intro h1; omega
    | succ r ih => intro _ hle; dsimp only; qsort_swap_step_a (E, esPtr, cur, i, j, hi, hj, r, ih, hCont)
  simpa only [Nat.sub_self, Nat.add_zero, rowsBytesSwapPrefix_zero] using
    hLoop E.elemSize E.elemSize_pos (Nat.le_refl _)

private theorem qsort_ninther_b78_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b i j : Nat} {v1 v2 v3 v4 v5 v6 v7 v8 : BitVec 64}
    (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hi : i < cur.length) (hj : j < cur.length)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hCont :
      (ptsTo esPtr .full (E.rowsBytes (listSwap cur i j)) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          79 [.int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
              .int .w64 v5, .int .w64 v6, .int .w64 v7, .int .w64 v8]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        78 [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
            .int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
            .int .w64 v5, .int .w64 v6, .int .w64 v7,
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)), .int .w64 v8] := by
  have hsLt : E.elemSize < 2 ^ 64 := ninther_elemSize_lt_pow64 E hLen25 hb hbnd
  have hLoop : ∀ (rem : Nat), 1 ≤ rem → rem ≤ E.elemSize →
      let k := E.elemSize - rem
      (ptsTo esPtr .full (rowsBytesSwapPrefix E cur i j k) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          78 [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i + k)),
              .int .w64 (BitVec.ofNat 64 rem),
              .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
              .int .w64 v5, .int .w64 v6, .int .w64 v7,
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j + k)), .int .w64 v8] := by
    intro rem; induction rem with
    | zero => intro h1; omega
    | succ r ih => intro _ hle; dsimp only; qsort_swap_step_a (E, esPtr, cur, i, j, hi, hj, r, ih, hCont)
  simpa only [Nat.sub_self, Nat.add_zero, rowsBytesSwapPrefix_zero] using
    hLoop E.elemSize E.elemSize_pos (Nat.le_refl _)

private theorem qsort_ninther_b84_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b i j : Nat} {v1 v2 v3 v4 v5 v6 : BitVec 64}
    (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hi : i < cur.length) (hj : j < cur.length)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hCont :
      (ptsTo esPtr .full (E.rowsBytes (listSwap cur i j)) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          85 [.int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 v1, .int .w64 v2, .int .w64 v3,
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
              .int .w64 v4,
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
              .int .w64 v5, .int .w64 v6]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        84 [.int .w64 0#64,
            .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 v1, .int .w64 v2, .int .w64 v3,
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
            .int .w64 v4,
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
            .int .w64 v5, .int .w64 v6] := by
  have hsLt : E.elemSize < 2 ^ 64 := ninther_elemSize_lt_pow64 E hLen25 hb hbnd
  have hLoop : ∀ (rem : Nat), 1 ≤ rem → rem ≤ E.elemSize →
      let k := E.elemSize - rem
      (ptsTo esPtr .full (rowsBytesSwapPrefix E cur i j k) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          84 [.int .w64 (BitVec.ofNat 64 k),
              .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 v1, .int .w64 v2, .int .w64 v3,
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
              .int .w64 v4,
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
              .int .w64 v5, .int .w64 v6] := by
    intro rem; induction rem with
    | zero => intro h1; omega
    | succ r ih => intro _ hle; dsimp only; qsort_swap_step_b (E, esPtr, cur, i, j, hi, hj, r, ih, hCont)
  simpa only [Nat.sub_self, rowsBytesSwapPrefix_zero] using
    hLoop E.elemSize E.elemSize_pos (Nat.le_refl _)

private theorem qsort_ninther_b83_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b : Nat} {swaps : BitVec 64}
    (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (h85 : ∀ (cur' : List α) (sw' : BitVec 64),
      SlicePerm cur cur' a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          85 [.int .w64 (BitVec.ofNat 64 E.elemSize),
              .int .w64 (0#64 - BitVec.ofNat 64 E.elemSize),
              .int .w64 sw',
              .int .w64 (BitVec.ofNat 64 a),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 3 * ((b - a) / 4)))),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
              .int .w64 (BitVec.ofNat 64 b),
              .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        83 [.int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 (0#64 - BitVec.ofNat 64 E.elemSize),
            .int .w64 swaps,
            .int .w64 (BitVec.ofNat 64 a),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 3 * ((b - a) / 4)))),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
            .int .w64 (BitVec.ofNat 64 b),
            .int .w64 cmpAddr] := by
  have hi2 : a + 2 * ((b - a) / 4) < cur.length := by omega
  have hi1 : a + (b - a) / 4 < cur.length := by omega
  qsort_enter; qsort_steps; qsort_br_step
  refine qsort_ninther_b84_wp E hLen25 hb hi2 hi1 hbnd ?_
  exact h85 (listSwap cur (a + 2 * ((b - a) / 4)) (a + (b - a) / 4)) swaps
    (SlicePerm.of_listSwap (by omega) (by omega) (by omega) (by omega) hb)

private theorem qsort_ninther_b80_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b : Nat} {swaps : BitVec 64}
    (h85 : ∀ (cur' : List α) (sw' : BitVec 64),
      SlicePerm cur cur' a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          85 [.int .w64 (BitVec.ofNat 64 E.elemSize),
              .int .w64 (0#64 - BitVec.ofNat 64 E.elemSize),
              .int .w64 sw',
              .int .w64 (BitVec.ofNat 64 a),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 3 * ((b - a) / 4)))),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
              .int .w64 (BitVec.ofNat 64 b),
              .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        80 [.int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 (0#64 - BitVec.ofNat 64 E.elemSize),
            .int .w64 swaps,
            .int .w64 (BitVec.ofNat 64 a),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 3 * ((b - a) / 4)))),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
            .int .w64 cmpAddr] := by
  qsort_enter; qsort_steps; qsort_br_step
  exact h85 cur swaps (SlicePerm.refl cur a b)

private theorem qsort_ninther_b77_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b : Nat} {swaps : BitVec 64}
    (hPerm : cur.Perm rows) (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (h85 : ∀ (cur' : List α) (sw' : BitVec 64),
      SlicePerm cur cur' a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          85 [.int .w64 (BitVec.ofNat 64 E.elemSize),
              .int .w64 (0#64 - BitVec.ofNat 64 E.elemSize),
              .int .w64 sw',
              .int .w64 (BitVec.ofNat 64 a),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 3 * ((b - a) / 4)))),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
              .int .w64 (BitVec.ofNat 64 b),
              .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        77 [.int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 (0#64 - BitVec.ofNat 64 E.elemSize),
            .int .w64 swaps,
            .int .w64 (BitVec.ofNat 64 a),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 3 * ((b - a) / 4)))),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 3 * ((b - a) / 4) - 1))),
            .int .w64 cmpAddr] := by
  have hi3 : a + 3 * ((b - a) / 4) < cur.length := by omega
  have hi3m : a + 3 * ((b - a) / 4) - 1 < cur.length := by omega
  have hi2 : a + 2 * ((b - a) / 4) < cur.length := by omega
  have hi1 : a + (b - a) / 4 < cur.length := by omega
  qsort_enter; qsort_steps; qsort_br_step
  refine qsort_ninther_b78_wp E hLen25 hb hi3 hi3m hbnd ?_
  let cur1 := listSwap cur (a + 3 * ((b - a) / 4)) (a + 3 * ((b - a) / 4) - 1)
  have hsp1 : SlicePerm cur cur1 a b :=
    SlicePerm.of_listSwap (by omega) (by omega) (by omega) (by omega) hb
  have hPerm1 : cur1.Perm rows :=
    (listSwap_perm cur (a + 3 * ((b - a) / 4)) (a + 3 * ((b - a) / 4) - 1)).trans hPerm
  have hb1 : b ≤ cur1.length := by simpa [cur1] using hb
  have hbnd1 : esPtr.toNat + E.elemSize * cur1.length ≤ 2 ^ 64 := by simpa [cur1] using hbnd
  -- B79: cmp(i2, i1)
  qsort_enter; qsort_steps
  refine wpOps_qsortCmp E (i := a + 2 * ((b - a) / 4)) (j := a + (b - a) / 4) (cur := cur1)
    rfl (by simp [envGetList, envGet])
    hPerm1 (by simpa [cur1] using hi2) (by simpa [cur1] using hi1) hbnd1
    (by sep_perm) fun r1 _ => ?_
  qsort_steps; qsort_cond_split
  · -- B81 -> B83 -> B84 -> B85
    qsort_enter; qsort_steps; qsort_br_step
    exact qsort_ninther_b83_wp E hLen25 hb1 hbnd1 fun cur2 sw2 hsp2 =>
      h85 cur2 sw2 (hsp1.trans hsp2)
  · -- B80 -> B85
    refine Entails.trans (by sep_perm)
      (qsort_ninther_b80_wp E (cur := cur1) fun cur2 sw2 hsp2 => ?_)
    exact Entails.trans (by sep_perm) (h85 cur2 sw2 (hsp1.trans hsp2))

private theorem qsort_ninther_b61_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b : Nat} {swaps : BitVec 64}
    (hPerm : cur.Perm rows) (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (h85 : ∀ (cur' : List α) (sw' : BitVec 64),
      SlicePerm cur cur' a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU64 (sp1 + 0xc0#64) .full swaps ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          85 [.int .w64 (BitVec.ofNat 64 E.elemSize),
              .int .w64 (0#64 - BitVec.ofNat 64 E.elemSize),
              .int .w64 sw',
              .int .w64 (BitVec.ofNat 64 a),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 3 * ((b - a) / 4)))),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
              .int .w64 (BitVec.ofNat 64 b),
              .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     ptsToU64 (sp1 + 0xc0#64) .full swaps ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        61 [.int .w64 (BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
            .int .w64 (BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
            .int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 (0#64 - BitVec.ofNat 64 E.elemSize),
            .int .w64 (BitVec.ofNat 64 a),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 3 * ((b - a) / 4)))),
            .int .w64 esPtr,
            .int .w64 (BitVec.ofNat 64 b),
            .int .w64 cmpAddr] := by
  have hi2 : a + 2 * ((b - a) / 4) < cur.length := by omega
  have hi1 : a + (b - a) / 4 < cur.length := by omega
  have hNe0 : BitVec.ofNat 64 E.elemSize ≠ 0#64 := ninther_elemSize_bv_ne_zero E hLen25 hb hbnd
  qsort_enter; qsort_steps
  refine wpOps_qsortCmp E (i := a + 2 * ((b - a) / 4)) (j := a + (b - a) / 4) (cur := cur)
    rfl (by simp [envGetList, envGet])
    hPerm hi2 hi1 hbnd (by sep_perm) fun r0 _ => ?_
  qsort_steps; qsort_cond_split
  · -- B63 -> B83 -> B84 -> B85
    qsort_enter; qsort_steps
    qsort_cond_true (by simp [envGet, Val.asBool, hNe0])
    exact qsort_ninther_b83_wp E hLen25 hb hbnd h85
  · -- B62 -> B85
    qsort_enter; qsort_steps; qsort_br_step
    exact h85 cur swaps (SlicePerm.refl cur a b)

private theorem qsort_ninther_b58_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b : Nat} {swaps : BitVec 64}
    (hPerm : cur.Perm rows) (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hLen64 : cur.length < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (h85 : ∀ (cur' : List α) (sw' : BitVec 64),
      SlicePerm cur cur' a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU64 (sp1 + 0x60#64) .full (BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))) ∗
       ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
       ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
       ptsToU64 (sp1 + 0xc0#64) .full swaps ∗
       ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          85 [.int .w64 (BitVec.ofNat 64 E.elemSize),
              .int .w64 (0#64 - BitVec.ofNat 64 E.elemSize),
              .int .w64 sw',
              .int .w64 (BitVec.ofNat 64 a),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 3 * ((b - a) / 4)))),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
              .int .w64 (BitVec.ofNat 64 b),
              .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     ptsToU64 (sp1 + 0x60#64) .full (BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))) ∗
     ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
     ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
     ptsToU64 (sp1 + 0xc0#64) .full swaps ∗
     ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        58 [.int .w64 (BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
            .int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 (BitVec.ofNat 64 a),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 3 * ((b - a) / 4)))),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 3 * ((b - a) / 4) - 1))),
            .int .w64 (BitVec.ofNat 64 (a + 3 * ((b - a) / 4)))] := by
  have hi3 : a + 3 * ((b - a) / 4) < cur.length := by omega
  have hi3m : a + 3 * ((b - a) / 4) - 1 < cur.length := by omega
  have hi3p : a + 3 * ((b - a) / 4) + 1 < cur.length := by omega
  have hi2 : a + 2 * ((b - a) / 4) < cur.length := by omega
  have hi1 : a + (b - a) / 4 < cur.length := by omega
  have hNe0 : BitVec.ofNat 64 E.elemSize ≠ 0#64 := ninther_elemSize_bv_ne_zero E hLen25 hb hbnd
  qsort_enter; qsort_steps
  refine wpOps_qsortCmp E (i := a + 3 * ((b - a) / 4) + 1) (j := a + 3 * ((b - a) / 4)) (cur := cur)
    rfl (by simp [envGetList, envGet, bv64_ofNat_add_one, bv64_add_mul_comm])
    hPerm hi3p hi3 hbnd (by sep_perm) fun r1 _ => ?_
  qsort_steps; qsort_cond_split
  · -- B65: cmp(i3+1, i3) < 0 -> B66 -> B67 -> B68
    qsort_enter; qsort_steps
    qsort_cond_false (by simp [envGet, Val.asBool, hNe0])
    qsort_enter; qsort_steps; qsort_br_step
    rw [bv64_ofNat_add_one, bv64_add_mul_comm]
    refine qsort_ninther_b67_wp E hLen25 hb
      (i := a + 3 * ((b - a) / 4) + 1) (j := a + 3 * ((b - a) / 4)) hi3p hi3 hbnd ?_
    let cur1 := listSwap cur (a + 3 * ((b - a) / 4) + 1) (a + 3 * ((b - a) / 4))
    have hsp1 : SlicePerm cur cur1 a b :=
      SlicePerm.of_listSwap (by omega) (by omega) (by omega) (by omega) hb
    have hPerm1 : cur1.Perm rows :=
      (listSwap_perm cur (a + 3 * ((b - a) / 4) + 1) (a + 3 * ((b - a) / 4))).trans hPerm
    have hb1 : b ≤ cur1.length := by simpa [cur1] using hb
    have hbnd1 : esPtr.toNat + E.elemSize * cur1.length ≤ 2 ^ 64 := by simpa [cur1] using hbnd
    -- B68: cmp(i3, i3-1)
    qsort_enter; qsort_steps
    refine wpOps_qsortCmp E (i := a + 3 * ((b - a) / 4)) (j := a + 3 * ((b - a) / 4) - 1) (cur := cur1)
      rfl (by simp [envGetList, envGet])
      hPerm1 (by simpa [cur1] using hi3) (by simpa [cur1] using hi3m) hbnd1
      (by sep_perm) fun r2 _ => ?_
    qsort_steps; qsort_cond_split
    · -- B76 -> B77
      qsort_enter; qsort_steps; qsort_br_step
      refine Entails.trans (by sep_perm)
        (qsort_ninther_b77_wp E hPerm1 hLen25 hb1 hbnd1 fun cur2 sw2 hsp2 => ?_)
      exact Entails.trans (by sep_perm) (h85 cur2 sw2 (hsp1.trans hsp2))
    · -- B69: cmp(i2, i1)
      qsort_enter; qsort_steps
      refine wpOps_qsortCmp E (i := a + 2 * ((b - a) / 4)) (j := a + (b - a) / 4) (cur := cur1)
        rfl (by simp [envGetList, envGet])
        hPerm1 (by simpa [cur1] using hi2) (by simpa [cur1] using hi1) hbnd1
        (by sep_perm) fun r3 _ => ?_
      qsort_steps; qsort_cond_split
      · -- B82 -> B83 -> B84 -> B85
        qsort_enter; qsort_steps; qsort_br_step
        exact qsort_ninther_b83_wp E hLen25 hb1 hbnd1 fun cur2 sw2 hsp2 =>
          h85 cur2 sw2 (hsp1.trans hsp2)
      · -- B70 -> B80 -> B85
        qsort_enter; qsort_steps; qsort_br_step
        refine Entails.trans (by sep_perm)
          (qsort_ninther_b80_wp E (cur := cur1) fun cur2 sw2 hsp2 => ?_)
        exact Entails.trans (by sep_perm) (h85 cur2 sw2 (hsp1.trans hsp2))
  · -- B59: cmp(i3+1, i3) >= 0 -> cmp(i3, i3-1)
    qsort_enter; qsort_steps
    refine wpOps_qsortCmp E (i := a + 3 * ((b - a) / 4)) (j := a + 3 * ((b - a) / 4) - 1) (cur := cur)
      rfl (by simp [envGetList, envGet])
      hPerm hi3 hi3m hbnd (by sep_perm) fun r2 _ => ?_
    qsort_steps; qsort_cond_split
    · -- B71 -> B77
      qsort_enter; qsort_steps
      qsort_cond_true (by simp [envGet, Val.asBool, hNe0])
      refine Entails.trans (by sep_perm)
        (qsort_ninther_b77_wp E hPerm hLen25 hb hbnd fun cur2 sw2 hsp2 => ?_)
      exact Entails.trans (by sep_perm) (h85 cur2 sw2 hsp2)
    · -- B60 -> B61 -> B85
      qsort_enter; qsort_steps; qsort_br_step
      refine Entails.trans (by sep_perm)
        (qsort_ninther_b61_wp E (swaps := swaps) hPerm hLen25 hb hbnd fun cur2 sw2 hsp2 => ?_)
      exact Entails.trans (by sep_perm) (h85 cur2 sw2 hsp2)

private theorem qsort_ninther_b54_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b : Nat} {swaps : BitVec 64}
    (hPerm : cur.Perm rows) (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hLen64 : cur.length < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (h85 : ∀ (cur' : List α) (sw' swC0' : BitVec 64),
      SlicePerm cur cur' a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU64 (sp1 + 0x60#64) .full (BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))) ∗
       ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
       ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
       ptsToU64 (sp1 + 0xc0#64) .full swC0' ∗
       ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          85 [.int .w64 (BitVec.ofNat 64 E.elemSize),
              .int .w64 (0#64 - BitVec.ofNat 64 E.elemSize),
              .int .w64 sw',
              .int .w64 (BitVec.ofNat 64 a),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 3 * ((b - a) / 4)))),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
              .int .w64 (BitVec.ofNat 64 b),
              .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     ptsToU64 (sp1 + 0x60#64) .full (BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))) ∗
     ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
     ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
     ptsToU64 (sp1 + 0xc0#64) .full swaps ∗
     ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        54 [.int .w64 (BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
            .int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 cmpAddr,
            .int .w64 (BitVec.ofNat 64 a),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 3 * ((b - a) / 4)))),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
            .int .w64 (BitVec.ofNat 64 (a + 3 * ((b - a) / 4)))] := by
  have hi3 : a + 3 * ((b - a) / 4) < cur.length := by omega
  have hi3m : a + 3 * ((b - a) / 4) - 1 < cur.length := by omega
  have hNe0 : BitVec.ofNat 64 E.elemSize ≠ 0#64 := ninther_elemSize_bv_ne_zero E hLen25 hb hbnd
  have hSubI3 : BitVec.ofNat 64 (a + 3 * ((b - a) / 4)) - 1#64 =
      BitVec.ofNat 64 (a + 3 * ((b - a) / 4) - 1) := bv64_ofNat_sub_one (by omega) (by omega)
  qsort_enter; qsort_steps
  refine wpOps_qsortCmp E (i := a + 3 * ((b - a) / 4)) (j := a + 3 * ((b - a) / 4) - 1) (cur := cur)
    rfl (by simp [envGetList, envGet, hSubI3, bv64_mul_ofNat_comm])
    hPerm hi3 hi3m hbnd (by sep_perm) fun r0 _ => ?_
  qsort_steps; qsort_cond_split
  · rw [hSubI3, bv64_mul_ofNat_comm]
    exact qsort_ninther_b58_wp E hPerm hLen25 hb hLen64 hbnd fun cur1 sw1 hsp1 =>
      h85 cur1 sw1 swaps hsp1
  · -- B55 -> B56 -> B57 -> B58
    qsort_enter; qsort_steps
    qsort_cond_false (by simp [envGet, Val.asBool, hNe0])
    qsort_enter; qsort_steps; qsort_br_step
    rw [hSubI3, bv64_mul_ofNat_comm]
    refine Entails.trans (by sep_perm) (qsort_ninther_b57_wp E hLen25 hb hi3 hi3m hbnd ?_)
    let cur1 := listSwap cur (a + 3 * ((b - a) / 4)) (a + 3 * ((b - a) / 4) - 1)
    have hsp1 : SlicePerm cur cur1 a b :=
      SlicePerm.of_listSwap (by omega) (by omega) (by omega) (by omega) hb
    have hPerm1 : cur1.Perm rows :=
      (listSwap_perm cur (a + 3 * ((b - a) / 4)) (a + 3 * ((b - a) / 4) - 1)).trans hPerm
    have hb1 : b ≤ cur1.length := by simpa [cur1] using hb
    have hLen64' : cur1.length < 2 ^ 64 := by simpa [cur1] using hLen64
    have hbnd1 : esPtr.toNat + E.elemSize * cur1.length ≤ 2 ^ 64 := by simpa [cur1] using hbnd
    refine Entails.trans (by sep_perm)
      (qsort_ninther_b58_wp E (swaps := swaps + 1#64) hPerm1 hLen25 hb1 hLen64' hbnd1
        fun cur2 sw2 hsp2 => ?_)
    exact Entails.trans (by sep_perm) (h85 cur2 sw2 (swaps + 1#64) (hsp1.trans hsp2))

/-! ### Stage 4 (`B85..B107`): Final `sort3` Tail, Reversal Loop & Exit Dispatch -/

private theorem qsort_ninther_b91_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b i j : Nat} {v1 v2 v3 v4 v5 v6 : BitVec 64}
    (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hi : i < cur.length) (hj : j < cur.length)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hCont :
      (ptsTo esPtr .full (E.rowsBytes (listSwap cur i j)) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          92 [.int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 v1, .int .w64 v2, .int .w64 v3,
              .int .w64 v4,
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
              .int .w64 v5, .int .w64 v6]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        91 [.int .w64 0#64,
            .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 v1, .int .w64 v2, .int .w64 v3,
            .int .w64 v4,
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
            .int .w64 v5, .int .w64 v6] := by
  have hsLt : E.elemSize < 2 ^ 64 := ninther_elemSize_lt_pow64 E hLen25 hb hbnd
  have hLoop : ∀ (rem : Nat), 1 ≤ rem → rem ≤ E.elemSize →
      let k := E.elemSize - rem
      (ptsTo esPtr .full (rowsBytesSwapPrefix E cur i j k) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          91 [.int .w64 (BitVec.ofNat 64 k),
              .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 v1, .int .w64 v2, .int .w64 v3,
              .int .w64 v4,
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
              .int .w64 v5, .int .w64 v6] := by
    intro rem; induction rem with
    | zero => intro h1; omega
    | succ r ih => intro _ hle; dsimp only; qsort_swap_step_b (E, esPtr, cur, i, j, hi, hj, r, ih, hCont)
  simpa only [Nat.sub_self, rowsBytesSwapPrefix_zero] using
    hLoop E.elemSize E.elemSize_pos (Nat.le_refl _)

private theorem qsort_ninther_b94_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b i j : Nat} {v1 v2 v3 v4 v5 : BitVec 64}
    (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hi : i < cur.length) (hj : j < cur.length)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hCont :
      (ptsTo esPtr .full (E.rowsBytes (listSwap cur i j)) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          95 [.int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 v1, .int .w64 v2,
              .int .w64 v3, .int .w64 v4, .int .w64 v5]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        94 [.int .w64 0#64,
            .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 v1, .int .w64 v2, .int .w64 v3,
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
            .int .w64 v4, .int .w64 v5] := by
  have hsLt : E.elemSize < 2 ^ 64 := ninther_elemSize_lt_pow64 E hLen25 hb hbnd
  have hLoop : ∀ (rem : Nat), 1 ≤ rem → rem ≤ E.elemSize →
      let k := E.elemSize - rem
      (ptsTo esPtr .full (rowsBytesSwapPrefix E cur i j k) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          94 [.int .w64 (BitVec.ofNat 64 k),
              .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 v1, .int .w64 v2, .int .w64 v3,
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
              .int .w64 v4, .int .w64 v5] := by
    intro rem; induction rem with
    | zero => intro h1; omega
    | succ r ih => intro _ hle; dsimp only; qsort_swap_step_b (E, esPtr, cur, i, j, hi, hj, r, ih, hCont)
  simpa only [Nat.sub_self, rowsBytesSwapPrefix_zero] using
    hLoop E.elemSize E.elemSize_pos (Nat.le_refl _)

private theorem qsort_ninther_b98_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b i j : Nat} {u1 u2 u3 u4 u5 v1 v2 v3 v4 v5 v6 : BitVec 64}
    (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hi : i < cur.length) (hj : j < cur.length)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hCont :
      (ptsTo esPtr .full (E.rowsBytes (listSwap cur i j)) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          99 [.int .w64 u1, .int .w64 u2, .int .w64 u3, .int .w64 u4, .int .w64 u5,
              .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4, .int .w64 v5, .int .w64 v6]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        98 [.int .w64 u1, .int .w64 u2, .int .w64 u3, .int .w64 u4, .int .w64 u5,
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
            .int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4, .int .w64 v5, .int .w64 v6] := by
  have hsLt : E.elemSize < 2 ^ 64 := ninther_elemSize_lt_pow64 E hLen25 hb hbnd
  have hLoop : ∀ (rem : Nat), 1 ≤ rem → rem ≤ E.elemSize →
      let k := E.elemSize - rem
      (ptsTo esPtr .full (rowsBytesSwapPrefix E cur i j k) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          98 [.int .w64 u1, .int .w64 u2, .int .w64 u3, .int .w64 u4, .int .w64 u5,
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i + k)),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j + k)),
              .int .w64 (BitVec.ofNat 64 rem),
              .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4, .int .w64 v5, .int .w64 v6] := by
    intro rem; induction rem with
    | zero => intro h1; omega
    | succ r ih => intro _ hle; dsimp only; qsort_swap_step_a (E, esPtr, cur, i, j, hi, hj, r, ih, hCont)
  simpa only [Nat.sub_self, Nat.add_zero, rowsBytesSwapPrefix_zero] using
    hLoop E.elemSize E.elemSize_pos (Nat.le_refl _)

private theorem qsort_ninther_rev_loop_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b : Nat}
    (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hLen64 : cur.length < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (h100 : ∀ (cur' : List α),
      SlicePerm cur cur' a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          100 [.int .w64 (BitVec.ofNat 64 (b - 1)),
               .int .w64 (BitVec.ofNat 64 E.elemSize),
               .int .w64 (BitVec.ofNat 64 a),
               .int .w64 esPtr,
               .int .w64 (BitVec.ofNat 64 b),
               .int .w64 cmpAddr]) :
    ∀ (d : Nat) (lo hi : Nat) (cur0 : List α),
      hi - lo ≤ d → a ≤ lo → lo < hi → hi < b →
      SlicePerm cur cur0 a b →
      (ptsTo esPtr .full (E.rowsBytes cur0) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          97 [.int .w64 (BitVec.ofNat 64 (b - 1)),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * hi)),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * lo)),
              .int .w64 (BitVec.ofNat 64 hi),
              .int .w64 (BitVec.ofNat 64 lo),
              .int .w64 (BitVec.ofNat 64 E.elemSize),
              .int .w64 (0#64 - BitVec.ofNat 64 E.elemSize),
              .int .w64 (BitVec.ofNat 64 a),
              .int .w64 esPtr,
              .int .w64 (BitVec.ofNat 64 b),
              .int .w64 cmpAddr] := by
  intro d
  induction d with
  | zero => intro lo hi cur0 hd _ hlt; omega
  | succ d' ih =>
    intro lo hi cur0 hd hlo hlt hhi hsp0
    have hLenEq : cur0.length = cur.length := hsp0.1.length_eq
    have hb0 : b ≤ cur0.length := by omega
    have hbnd0 : esPtr.toNat + E.elemSize * cur0.length ≤ 2 ^ 64 := by simpa [hLenEq] using hbnd
    have hloLt : lo < cur0.length := by omega
    have hhiLt : hi < cur0.length := by omega
    qsort_enter; qsort_steps; qsort_br_step
    refine qsort_ninther_b98_wp E hLen25 hb0 hloLt hhiLt hbnd0 ?_
    let cur1 := listSwap cur0 lo hi
    have hsp1 : SlicePerm cur cur1 a b :=
      hsp0.trans (SlicePerm.of_listSwap hlo (by omega) (by omega) hhi hb0)
    -- B99: lo' = lo + 1, hi' = hi - 1, ptrHi' = ptrHi - elemSize, ptrLo' = ptrLo + elemSize
    qsort_enter; qsort_steps
    have hAddLo : BitVec.ofNat 64 lo + 1#64 = BitVec.ofNat 64 (lo + 1) := bv64_ofNat_add_one lo
    have hSubHi : BitVec.ofNat 64 hi - 1#64 = BitVec.ofNat 64 (hi - 1) :=
      bv64_ofNat_sub_one (by omega) (by omega)
    rw [hAddLo, hSubHi]
    by_cases hNext : lo + 1 < hi - 1
    · have hUlt : (BitVec.ofNat 64 (lo + 1)).ult (BitVec.ofNat 64 (hi - 1)) = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, show lo + 1 < 2 ^ 64 by omega,
          show hi - 1 < 2 ^ 64 by omega, Nat.mod_eq_of_lt, decide_eq_true_eq]
        exact hNext
      qsort_cond_true (by simp [envGet, Val.asBool, hUlt])
      rw [bv64_sub_neg_elem_ptr esPtr E.elemSize hi (by omega),
          bv64_elem_ptr_add_step esPtr E.elemSize lo]
      exact ih (lo + 1) (hi - 1) cur1 (by omega) (by omega) hNext (by omega) hsp1
    · have hUlt : (BitVec.ofNat 64 (lo + 1)).ult (BitVec.ofNat 64 (hi - 1)) = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, show lo + 1 < 2 ^ 64 by omega,
          show hi - 1 < 2 ^ 64 by omega, Nat.mod_eq_of_lt, decide_eq_false_iff_not]
        exact hNext
      qsort_cond_false (by simp [envGet, Val.asBool, hUlt])
      exact h100 cur1 hsp1

private theorem qsort_ninther_b107_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b : Nat} {wasBal wasPart : Bool} {vA8 vC0 : BitVec 64}
    (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length) (hLen64 : cur.length < 2 ^ 64)
    (h108 : ∀ (piv : Nat), a ≤ piv → piv < b →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
       ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
       ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗
       ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
       ptsToUninit (sp1 + 0xa0#64) 8 ∗
       ptsToUninit (sp1 + 0xa8#64) 8 ∗
       ptsToUninit (sp1 + 0xc0#64) 16 ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          108 [.int .w64 (BitVec.ofNat 64 piv),
               .int .w64 (BitVec.ofNat 64 E.elemSize),
               .int .w64 (BitVec.ofNat 64 a),
               .int .w64 esPtr,
               .int .w64 cmpAddr])
    (h187 : ∀ (piv : Nat), a ≤ piv → piv < b → wasBal = true → wasPart = true →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
       ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
       ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗
       ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
       ptsToUninit (sp1 + 0xa0#64) 8 ∗
       ptsToUninit (sp1 + 0xa8#64) 8 ∗
       ptsToUninit (sp1 + 0xc0#64) 16 ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          187 [.int .w64 (BitVec.ofNat 64 piv),
               .int .w64 (BitVec.ofNat 64 E.elemSize),
               .int .w64 (BitVec.ofNat 64 a),
               .int .w64 esPtr,
               .int .w64 (BitVec.ofNat 64 b),
               .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
     ptsToU64 (sp1 + 0xa0#64) .full (BitVec.ofNat 64 (2 * ((b - a) / 4))) ∗
     ptsToU64 (sp1 + 0xa8#64) .full vA8 ∗
     ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗
     ptsToU64 (sp1 + 0xc0#64) .full vC0 ∗
     ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 (a + 2 * ((b - a) / 4))) ∗
     ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        107 [.int .w64 (BitVec.ofNat 64 (b - 1)),
             .int .w64 (BitVec.ofNat 64 E.elemSize),
             .int .w64 (BitVec.ofNat 64 a),
             .int .w64 esPtr,
             .int .w64 (BitVec.ofNat 64 b),
             .int .w64 cmpAddr] := by
  let piv := b - 1 - 2 * ((b - a) / 4)
  have hSubPiv : BitVec.ofNat 64 (b - 1) - BitVec.ofNat 64 (2 * ((b - a) / 4)) =
      BitVec.ofNat 64 piv := bv64_ofNat_sub_ofNat (by omega) (by omega)
  qsort_enter; qsort_steps
  rw [hSubPiv]
  have hRecl := qsort_reclaim_ninther_scratch sp1
    (BitVec.ofNat 64 (2 * ((b - a) / 4))) vA8 vC0 (BitVec.ofNat 64 (a + 2 * ((b - a) / 4)))
  cases wasBal <;> cases wasPart
  · qsort_cond_false rfl
    refine Entails.trans (by sep_perm) (qsort_bupd_frame hRecl ?_ (qsortWpBlk_108_bupd E))
    exact Entails.trans (by sep_perm) (h108 piv (by omega) (by omega))
  · qsort_cond_false rfl
    refine Entails.trans (by sep_perm) (qsort_bupd_frame hRecl ?_ (qsortWpBlk_108_bupd E))
    exact Entails.trans (by sep_perm) (h108 piv (by omega) (by omega))
  · qsort_cond_false rfl
    refine Entails.trans (by sep_perm) (qsort_bupd_frame hRecl ?_ (qsortWpBlk_108_bupd E))
    exact Entails.trans (by sep_perm) (h108 piv (by omega) (by omega))
  · qsort_cond_true rfl
    refine Entails.trans (by sep_perm) (qsort_bupd_frame hRecl ?_ (qsortWpBlk_187_bupd E))
    exact Entails.trans (by sep_perm) (h187 piv (by omega) (by omega) rfl rfl)

private theorem qsort_ninther_b102_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b : Nat} {wasBal wasPart : Bool} {swaps vA8 vC0 : BitVec 64}
    (hLen25 : 25 ≤ b - a)
    (h108 : ∀ (piv : Nat), a ≤ piv → piv < b →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
       ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
       ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗
       ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
       ptsToUninit (sp1 + 0xa0#64) 8 ∗
       ptsToUninit (sp1 + 0xa8#64) 8 ∗
       ptsToUninit (sp1 + 0xc0#64) 16 ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          108 [.int .w64 (BitVec.ofNat 64 piv),
               .int .w64 (BitVec.ofNat 64 E.elemSize),
               .int .w64 (BitVec.ofNat 64 a),
               .int .w64 esPtr,
               .int .w64 cmpAddr])
    (h187 : ∀ (piv : Nat), a ≤ piv → piv < b → wasBal = true → wasPart = true →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
       ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
       ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗
       ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
       ptsToUninit (sp1 + 0xa0#64) 8 ∗
       ptsToUninit (sp1 + 0xa8#64) 8 ∗
       ptsToUninit (sp1 + 0xc0#64) 16 ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          187 [.int .w64 (BitVec.ofNat 64 piv),
               .int .w64 (BitVec.ofNat 64 E.elemSize),
               .int .w64 (BitVec.ofNat 64 a),
               .int .w64 esPtr,
               .int .w64 (BitVec.ofNat 64 b),
               .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
     ptsToU64 (sp1 + 0xa0#64) .full (BitVec.ofNat 64 (2 * ((b - a) / 4))) ∗
     ptsToU64 (sp1 + 0xa8#64) .full vA8 ∗
     ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗
     ptsToU64 (sp1 + 0xc0#64) .full vC0 ∗
     ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 (a + 2 * ((b - a) / 4))) ∗
     ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        102 [.int .w64 (BitVec.ofNat 64 E.elemSize),
             .int .w64 swaps,
             .int .w64 (BitVec.ofNat 64 a),
             .int .w64 (BitVec.ofNat 64 b),
             .int .w64 cmpAddr] := by
  let piv := a + 2 * ((b - a) / 4)
  have hRecl := qsort_reclaim_ninther_scratch sp1
    (BitVec.ofNat 64 (2 * ((b - a) / 4))) vA8 vC0 (BitVec.ofNat 64 piv)
  qsort_enter; qsort_steps; qsort_cond_split
  · refine Entails.trans (by sep_perm) (qsort_bupd_frame hRecl ?_ (qsortWpBlk_108_bupd E))
    exact Entails.trans (by sep_perm) (h108 piv (by omega) (by omega))
  · -- B103 -> B108 / B104 -> B187
    qsort_enter; qsort_steps
    cases wasBal <;> cases wasPart
    · qsort_cond_true rfl
      refine Entails.trans (by sep_perm) (qsort_bupd_frame hRecl ?_ (qsortWpBlk_108_bupd E))
      exact Entails.trans (by sep_perm) (h108 piv (by omega) (by omega))
    · qsort_cond_true rfl
      refine Entails.trans (by sep_perm) (qsort_bupd_frame hRecl ?_ (qsortWpBlk_108_bupd E))
      exact Entails.trans (by sep_perm) (h108 piv (by omega) (by omega))
    · qsort_cond_true rfl
      refine Entails.trans (by sep_perm) (qsort_bupd_frame hRecl ?_ (qsortWpBlk_108_bupd E))
      exact Entails.trans (by sep_perm) (h108 piv (by omega) (by omega))
    · qsort_cond_false rfl
      qsort_enter; qsort_steps; qsort_br_step
      refine Entails.trans (by sep_perm) (qsort_bupd_frame hRecl ?_ (qsortWpBlk_187_bupd E))
      exact Entails.trans (by sep_perm) (h187 piv (by omega) (by omega) rfl rfl)

private theorem qsort_ninther_b93_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b : Nat} {wasBal wasPart : Bool} {swaps vA8 vC0 : BitVec 64}
    (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hLen64 : cur.length < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (h108 : ∀ (cur' : List α) (piv : Nat), SlicePerm cur cur' a b → a ≤ piv → piv < b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
       ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗
       ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
       ptsToUninit (sp1 + 0xa0#64) 8 ∗
       ptsToUninit (sp1 + 0xa8#64) 8 ∗
       ptsToUninit (sp1 + 0xc0#64) 16 ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          108 [.int .w64 (BitVec.ofNat 64 piv),
               .int .w64 (BitVec.ofNat 64 E.elemSize),
               .int .w64 (BitVec.ofNat 64 a),
               .int .w64 esPtr,
               .int .w64 cmpAddr])
    (h187 : ∀ (cur' : List α) (piv : Nat),
      SlicePerm cur cur' a b → a ≤ piv → piv < b → wasBal = true → wasPart = true →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
       ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗
       ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
       ptsToUninit (sp1 + 0xa0#64) 8 ∗
       ptsToUninit (sp1 + 0xa8#64) 8 ∗
       ptsToUninit (sp1 + 0xc0#64) 16 ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          187 [.int .w64 (BitVec.ofNat 64 piv),
               .int .w64 (BitVec.ofNat 64 E.elemSize),
               .int .w64 (BitVec.ofNat 64 a),
               .int .w64 esPtr,
               .int .w64 (BitVec.ofNat 64 b),
               .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
     ptsToU64 (sp1 + 0xa0#64) .full (BitVec.ofNat 64 (2 * ((b - a) / 4))) ∗
     ptsToU64 (sp1 + 0xa8#64) .full vA8 ∗
     ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗
     ptsToU64 (sp1 + 0xc0#64) .full vC0 ∗
     ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 (a + 2 * ((b - a) / 4))) ∗
     ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        93 [.int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 (0#64 - BitVec.ofNat 64 E.elemSize),
            .int .w64 swaps,
            .int .w64 (BitVec.ofNat 64 a),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
            .int .w64 (BitVec.ofNat 64 b),
            .int .w64 cmpAddr] := by
  have hi2 : a + 2 * ((b - a) / 4) < cur.length := by omega
  have hi1 : a + (b - a) / 4 < cur.length := by omega
  qsort_enter; qsort_steps; qsort_br_step
  refine qsort_ninther_b94_wp E hLen25 hb hi2 hi1 hbnd ?_
  let cur1 := listSwap cur (a + 2 * ((b - a) / 4)) (a + (b - a) / 4)
  have hsp1 : SlicePerm cur cur1 a b :=
    SlicePerm.of_listSwap (by omega) (by omega) (by omega) (by omega) hb
  have hb1 : b ≤ cur1.length := by simpa [cur1] using hb
  have hLen64' : cur1.length < 2 ^ 64 := by simpa [cur1] using hLen64
  have hbnd1 : esPtr.toNat + E.elemSize * cur1.length ≤ 2 ^ 64 := by simpa [cur1] using hbnd
  -- B95: if swaps != 11 -> B108, else B96 -> reversal loop B97..B100 -> B107
  qsort_enter; qsort_steps; qsort_cond_split
  · let piv := a + 2 * ((b - a) / 4)
    have hRecl := qsort_reclaim_ninther_scratch sp1
      (BitVec.ofNat 64 (2 * ((b - a) / 4))) vA8 vC0 (BitVec.ofNat 64 piv)
    refine Entails.trans (by sep_perm) (qsort_bupd_frame hRecl ?_ (qsortWpBlk_108_bupd E))
    exact Entails.trans (by sep_perm) (h108 cur1 piv hsp1 (by omega) (by omega))
  · -- B96 -> B97
    qsort_enter; qsort_steps; qsort_br_step
    have hSubB : BitVec.ofNat 64 b - 1#64 = BitVec.ofNat 64 (b - 1) :=
      bv64_ofNat_sub_one (by omega) (by omega)
    rw [hSubB, bv64_mul_ofNat, bv64_mul_ofNat]
    refine qsort_ninther_rev_loop_wp E hLen25 hb1 hLen64' hbnd1
      (fun cur2 hsp2 => ?_) (b - 1 - a) a (b - 1) cur1 (Nat.le_refl _) (Nat.le_refl _)
      (by omega) (by omega) (SlicePerm.refl cur1 a b)
    qsort_enter; qsort_steps; qsort_br_step
    have hb2 : b ≤ cur2.length := by rw [hsp2.1.length_eq]; exact hb1
    have hLen64'' : cur2.length < 2 ^ 64 := by rw [hsp2.1.length_eq]; exact hLen64'
    exact qsort_ninther_b107_wp E hLen25 hb2 hLen64''
      (fun piv hlo hhi => h108 cur2 piv (hsp1.trans hsp2) hlo hhi)
      (fun piv hlo hhi hBal hPart => h187 cur2 piv (hsp1.trans hsp2) hlo hhi hBal hPart)

private theorem qsort_ninther_b85_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b : Nat} {wasBal wasPart : Bool} {swaps vA8 vC0 : BitVec 64}
    (hPerm : cur.Perm rows) (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hLen64 : cur.length < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (h108 : ∀ (cur' : List α) (piv : Nat), SlicePerm cur cur' a b → a ≤ piv → piv < b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
       ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗
       ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
       ptsToUninit (sp1 + 0xa0#64) 8 ∗
       ptsToUninit (sp1 + 0xa8#64) 8 ∗
       ptsToUninit (sp1 + 0xc0#64) 16 ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          108 [.int .w64 (BitVec.ofNat 64 piv),
               .int .w64 (BitVec.ofNat 64 E.elemSize),
               .int .w64 (BitVec.ofNat 64 a),
               .int .w64 esPtr,
               .int .w64 cmpAddr])
    (h187 : ∀ (cur' : List α) (piv : Nat),
      SlicePerm cur cur' a b → a ≤ piv → piv < b → wasBal = true → wasPart = true →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
       ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗
       ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
       ptsToUninit (sp1 + 0xa0#64) 8 ∗
       ptsToUninit (sp1 + 0xa8#64) 8 ∗
       ptsToUninit (sp1 + 0xc0#64) 16 ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          187 [.int .w64 (BitVec.ofNat 64 piv),
               .int .w64 (BitVec.ofNat 64 E.elemSize),
               .int .w64 (BitVec.ofNat 64 a),
               .int .w64 esPtr,
               .int .w64 (BitVec.ofNat 64 b),
               .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
     ptsToU64 (sp1 + 0xa0#64) .full (BitVec.ofNat 64 (2 * ((b - a) / 4))) ∗
     ptsToU64 (sp1 + 0xa8#64) .full vA8 ∗
     ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗
     ptsToU64 (sp1 + 0xc0#64) .full vC0 ∗
     ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 (a + 2 * ((b - a) / 4))) ∗
     ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        85 [.int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 (0#64 - BitVec.ofNat 64 E.elemSize),
            .int .w64 swaps,
            .int .w64 (BitVec.ofNat 64 a),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 3 * ((b - a) / 4)))),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
            .int .w64 (BitVec.ofNat 64 b),
            .int .w64 cmpAddr] := by
  have hi3 : a + 3 * ((b - a) / 4) < cur.length := by omega
  have hi2 : a + 2 * ((b - a) / 4) < cur.length := by omega
  have hi1 : a + (b - a) / 4 < cur.length := by omega
  have hNe0 : BitVec.ofNat 64 E.elemSize ≠ 0#64 := ninther_elemSize_bv_ne_zero E hLen25 hb hbnd
  qsort_enter; qsort_steps
  refine wpOps_qsortCmp E (i := a + 3 * ((b - a) / 4)) (j := a + 2 * ((b - a) / 4)) (cur := cur)
    rfl (by simp [envGetList, envGet])
    hPerm hi3 hi2 hbnd (by sep_perm) fun r1 _ => ?_
  qsort_steps; qsort_cond_split
  · -- B89 -> B90 -> B91 (swap i3, i2) -> B92
    qsort_enter; qsort_steps
    qsort_cond_false (by simp [envGet, Val.asBool, hNe0])
    qsort_enter; qsort_steps; qsort_br_step
    refine qsort_ninther_b91_wp E hLen25 hb hi3 hi2 hbnd ?_
    let cur1 := listSwap cur (a + 3 * ((b - a) / 4)) (a + 2 * ((b - a) / 4))
    have hsp1 : SlicePerm cur cur1 a b :=
      SlicePerm.of_listSwap (by omega) (by omega) (by omega) (by omega) hb
    have hPerm1 : cur1.Perm rows :=
      (listSwap_perm cur (a + 3 * ((b - a) / 4)) (a + 2 * ((b - a) / 4))).trans hPerm
    have hb1 : b ≤ cur1.length := by simpa [cur1] using hb
    have hLen64' : cur1.length < 2 ^ 64 := by simpa [cur1] using hLen64
    have hbnd1 : esPtr.toNat + E.elemSize * cur1.length ≤ 2 ^ 64 := by simpa [cur1] using hbnd
    -- B92: cmp(i2, i1)
    qsort_enter; qsort_steps
    refine wpOps_qsortCmp E (i := a + 2 * ((b - a) / 4)) (j := a + (b - a) / 4) (cur := cur1)
      rfl (by simp [envGetList, envGet])
      hPerm1 (by simpa [cur1] using hi2) (by simpa [cur1] using hi1) hbnd1
      (by sep_perm) fun r2 _ => ?_
    qsort_steps; qsort_cond_split
    · exact qsort_ninther_b102_wp E hLen25
        (fun piv hlo hhi => h108 cur1 piv hsp1 hlo hhi)
        (fun piv hlo hhi hBal hPart => h187 cur1 piv hsp1 hlo hhi hBal hPart)
    · exact qsort_ninther_b93_wp E hLen25 hb1 hLen64' hbnd1
        (fun cur2 piv hsp2 hlo hhi => h108 cur2 piv (hsp1.trans hsp2) hlo hhi)
        (fun cur2 piv hsp2 hlo hhi hBal hPart => h187 cur2 piv (hsp1.trans hsp2) hlo hhi hBal hPart)
  · -- B86: cmp(i2, i1)
    qsort_enter; qsort_steps
    refine wpOps_qsortCmp E (i := a + 2 * ((b - a) / 4)) (j := a + (b - a) / 4) (cur := cur)
      rfl (by simp [envGetList, envGet])
      hPerm hi2 hi1 hbnd (by sep_perm) fun r2 _ => ?_
    qsort_steps; qsort_cond_split
    · exact qsort_ninther_b102_wp E hLen25
        (fun piv hlo hhi => h108 cur piv (SlicePerm.refl cur a b) hlo hhi)
        (fun piv hlo hhi hBal hPart => h187 cur piv (SlicePerm.refl cur a b) hlo hhi hBal hPart)
    · -- B87 -> B93
      qsort_enter; qsort_steps
      qsort_cond_true (by simp [envGet, Val.asBool, hNe0])
      exact qsort_ninther_b93_wp E hLen25 hb hLen64 hbnd h108 h187

/-! ### Public Region 5 Entrypoints (`B18 → {108, 187}` and `B75 → 18`) -/

/-- Region 5 main theorem (`B18..B107` of `qsortBodyFn`):
    Performs median-of-3 / ninther pivot selection and reverse-sorted check + reversal on `[a, b)`
    for `b - a ≥ 25`, preserving `SlicePerm cur cur' a b`, `QsortConstOwn`, active slots
    (`wasBal` at `0xb8`, `a` at `0xd8`), initializing live partition-phase slots (`0x78 := b - a`,
    `0x90 := b`, `0xb0 := wasPart`), reclaiming all internal scratch slots (`0x60` 8B, `0xa0` 8B,
    `0xa8` 8B, `0xc0` 16B) back to `ptsToUninit`, and dispatching to either:
    - block `108` (`partitionLeft` / `partitionBlock` guard) with `a ≤ piv < b`, or
    - block `187` (`partialInsertionSort` fast path) with `a ≤ piv < b ∧ wasBal ∧ wasPart`. -/
public theorem qsort_ninther_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b : Nat} {wasBal wasPart : Bool}
    (hPerm : cur.Perm rows) (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hLen64 : cur.length < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (h108 : ∀ (cur' : List α) (piv : Nat), SlicePerm cur cur' a b → a ≤ piv → piv < b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
       ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
       ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
       ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
       ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗
       ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
       ptsToUninit (sp1 + 0x60#64) 8 ∗
       ptsToUninit (sp1 + 0xa0#64) 8 ∗
       ptsToUninit (sp1 + 0xa8#64) 8 ∗
       ptsToUninit (sp1 + 0xc0#64) 16 ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          108 [.int .w64 (BitVec.ofNat 64 piv),
               .int .w64 (BitVec.ofNat 64 E.elemSize),
               .int .w64 (BitVec.ofNat 64 a),
               .int .w64 esPtr,
               .int .w64 cmpAddr])
    (h187 : ∀ (cur' : List α) (piv : Nat),
      SlicePerm cur cur' a b → a ≤ piv → piv < b → wasBal = true → wasPart = true →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
       ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
       ptsToU64 (sp1 + 0x78#64) .full (BitVec.ofNat 64 (b - a)) ∗
       ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
       ptsToU64 (sp1 + 0xb0#64) .full (if wasPart then 1#64 else 0#64) ∗
       ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
       ptsToUninit (sp1 + 0x60#64) 8 ∗
       ptsToUninit (sp1 + 0xa0#64) 8 ∗
       ptsToUninit (sp1 + 0xa8#64) 8 ∗
       ptsToUninit (sp1 + 0xc0#64) 16 ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          187 [.int .w64 (BitVec.ofNat 64 piv),
               .int .w64 (BitVec.ofNat 64 E.elemSize),
               .int .w64 (BitVec.ofNat 64 a),
               .int .w64 esPtr,
               .int .w64 (BitVec.ofNat 64 b),
               .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
     ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
     ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗
     ptsToUninit (sp1 + 0x60#64) 8 ∗
     ptsToUninit (sp1 + 0x78#64) 8 ∗
     ptsToUninit (sp1 + 0x90#64) 8 ∗
     ptsToUninit (sp1 + 0xa0#64) 24 ∗
     ptsToUninit (sp1 + 0xc0#64) 16 ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        18 [.int .w64 (BitVec.ofNat 64 (b - a)),
            .int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 (if wasPart then 1#64 else 0#64),
            .int .w64 (BitVec.ofNat 64 a),
            .int .w64 esPtr,
            .int .w64 (BitVec.ofNat 64 b),
            .int .w64 cmpAddr] := by
  rw [qsortConstOwn_eq, ptsToUninit_a0_split, ptsToUninit_c0_split]
  have hLshr : BitVec.ofNat 64 (b - a) >>> (2 : Nat) = BitVec.ofNat 64 ((b - a) / 4) :=
    bv64_lshr2_ofNat (by omega)
  have hShl : BitVec.ofNat 64 ((b - a) / 4) <<< (1 : Nat) =
      BitVec.ofNat 64 (2 * ((b - a) / 4)) := bv64_shl1_ofNat (by omega)
  have hI1 : BitVec.ofNat 64 ((b - a) / 4) + BitVec.ofNat 64 a =
      BitVec.ofNat 64 (a + (b - a) / 4) := by rw [bv64_ofNat_add_ofNat]; congr 1; omega
  have hI2 : BitVec.ofNat 64 (2 * ((b - a) / 4)) + BitVec.ofNat 64 a =
      BitVec.ofNat 64 (a + 2 * ((b - a) / 4)) := by rw [bv64_ofNat_add_ofNat]; congr 1; omega
  have hI3 : BitVec.ofNat 64 (a + 2 * ((b - a) / 4)) + BitVec.ofNat 64 ((b - a) / 4) =
      BitVec.ofNat 64 (a + 3 * ((b - a) / 4)) := by rw [bv64_ofNat_add_ofNat]; congr 1; omega
  qsort_enter; qsort_steps
  simp only [ptsTo_encodeLE_w64]
  rw [hLshr, hShl, hI1, hI2, hI3, bv64_mul_ofNat_comm]
  qsort_cond_split
  · -- Short path (len <= 49): B26 -> B61 -> B85 -> {108, 187}
    qsort_enter; qsort_steps; qsort_br_step
    simp only [ptsTo_encodeLE_w64]
    rw [bv64_mul_ofNat_comm, bv64_mul_ofNat_comm]
    refine Entails.trans (by sep_perm)
      (qsort_ninther_b61_wp E (swaps := 0#64) hPerm hLen25 hb hbnd fun cur1 sw1 hsp1 => ?_)
    have hPerm1 : cur1.Perm rows := hsp1.1.trans hPerm
    have hb1 : b ≤ cur1.length := by rw [hsp1.1.length_eq]; exact hb
    have hLen64' : cur1.length < 2 ^ 64 := by rw [hsp1.1.length_eq]; exact hLen64
    have hbnd1 : esPtr.toNat + E.elemSize * cur1.length ≤ 2 ^ 64 := by
      rw [hsp1.1.length_eq]; exact hbnd
    refine Entails.trans (by sep_perm)
      (qsort_ninther_b85_wp E (wasBal := wasBal) (wasPart := wasPart)
        (vA8 := BitVec.ofNat 64 (a + 3 * ((b - a) / 4))) (vC0 := 0#64)
        hPerm1 hLen25 hb1 hLen64' hbnd1
        (fun cur2 piv hsp2 hlo hhi => ?_)
        (fun cur2 piv hsp2 hlo hhi hBal hPart => ?_))
    · rw [qsortConstOwn_eq] at h108
      exact Entails.trans (by sep_perm) (h108 cur2 piv (hsp1.trans hsp2) hlo hhi)
    · rw [qsortConstOwn_eq] at h187
      exact Entails.trans (by sep_perm) (h187 cur2 piv (hsp1.trans hsp2) hlo hhi hBal hPart)
  · -- Ninther path (len > 49): B19 -> B37 -> B54 -> B85 -> {108, 187}
    refine Entails.trans (by sep_perm)
      (qsort_ninther_b19_wp E hPerm hLen25 hb hLen64 hbnd fun cur1 sw1 hsp1 => ?_)
    have hPerm1 : cur1.Perm rows := hsp1.1.trans hPerm
    have hb1 : b ≤ cur1.length := by rw [hsp1.1.length_eq]; exact hb
    have hLen64' : cur1.length < 2 ^ 64 := by rw [hsp1.1.length_eq]; exact hLen64
    have hbnd1 : esPtr.toNat + E.elemSize * cur1.length ≤ 2 ^ 64 := by
      rw [hsp1.1.length_eq]; exact hbnd
    refine Entails.trans (by sep_perm)
      (qsort_ninther_b37_wp E hPerm1 hLen25 hb1 hLen64' hbnd1 fun cur2 sw2 hsp2 => ?_)
    have hsp12 : SlicePerm cur cur2 a b := hsp1.trans hsp2
    have hPerm2 : cur2.Perm rows := hsp12.1.trans hPerm
    have hb2 : b ≤ cur2.length := by rw [hsp12.1.length_eq]; exact hb
    have hLen64'' : cur2.length < 2 ^ 64 := by rw [hsp12.1.length_eq]; exact hLen64
    have hbnd2 : esPtr.toNat + E.elemSize * cur2.length ≤ 2 ^ 64 := by
      rw [hsp12.1.length_eq]; exact hbnd
    refine Entails.trans (by sep_perm)
      (qsort_ninther_b54_wp E (swaps := sw2) hPerm2 hLen25 hb2 hLen64'' hbnd2
        fun cur3 sw3 swC0 hsp3 => ?_)
    have hsp13 : SlicePerm cur cur3 a b := hsp12.trans hsp3
    have hPerm3 : cur3.Perm rows := hsp13.1.trans hPerm
    have hb3 : b ≤ cur3.length := by rw [hsp13.1.length_eq]; exact hb
    have hLen64''' : cur3.length < 2 ^ 64 := by rw [hsp13.1.length_eq]; exact hLen64
    have hbnd3 : esPtr.toNat + E.elemSize * cur3.length ≤ 2 ^ 64 := by
      rw [hsp13.1.length_eq]; exact hbnd
    have hRecl60 := ptsToU64_bupd_uninit (sp1 + 0x60#64)
      (BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4)))
    refine Entails.trans (by sep_perm)
      (qsort_ninther_b85_wp E (wasBal := wasBal) (wasPart := wasPart)
        (vA8 := BitVec.ofNat 64 (a + 3 * ((b - a) / 4))) (vC0 := swC0)
        hPerm3 hLen25 hb3 hLen64''' hbnd3
        (fun cur4 piv hsp4 hlo hhi => ?_)
        (fun cur4 piv hsp4 hlo hhi hBal hPart => ?_))
    · rw [qsortConstOwn_eq] at h108
      refine Entails.trans (by sep_perm) (qsort_bupd_frame hRecl60 ?_ (qsortWpBlk_108_bupd E))
      exact Entails.trans (by sep_perm) (h108 cur4 piv (hsp13.trans hsp4) hlo hhi)
    · rw [qsortConstOwn_eq] at h187
      refine Entails.trans (by sep_perm) (qsort_bupd_frame hRecl60 ?_ (qsortWpBlk_187_bupd E))
      exact Entails.trans (by sep_perm) (h187 cur4 piv (hsp13.trans hsp4) hlo hhi hBal hPart)

/-- Block `75 → 18` (`breakPatterns` call + `limit` decrement when `wasBalanced = false`). -/
public theorem qsort_breakPatterns_step_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b limit : Nat} {wasPart : Bool}
    (hPerm : cur.Perm rows) (hab : a ≤ b) (hb : b ≤ cur.length)
    (hLen64 : cur.length < 2 ^ 64)
    (hLimPos : 1 ≤ limit) (hLim64 : limit < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (h18 : ∀ (cur' : List α), SlicePerm cur cur' a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗
       QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
       ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 (limit - 1)) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          18 [.int .w64 (BitVec.ofNat 64 (b - a)),
              .int .w64 (BitVec.ofNat 64 E.elemSize),
              .int .w64 (if wasPart then 1#64 else 0#64),
              .int .w64 (BitVec.ofNat 64 a),
              .int .w64 esPtr,
              .int .w64 (BitVec.ofNat 64 b),
              .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗
     QsortConstOwn sp1 esPtr wrapAddr cmpAddr E.elemSize ∗
     ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 limit) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        75 [.int .w64 (BitVec.ofNat 64 (b - a)),
            .int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 (if wasPart then 1#64 else 0#64),
            .int .w64 (BitVec.ofNat 64 a),
            .int .w64 esPtr,
            .int .w64 (BitVec.ofNat 64 b),
            .int .w64 cmpAddr] := by
  rw [qsortConstOwn_eq]
  qsort_enter; qsort_steps
  refine wpOps_qsortBreakPatterns E (a := a) (b := b) (cur := cur)
    (by simp [envGetList, envGet]) hPerm hab hb hLen64 hbnd (by sep_perm) fun cur' hsp => ?_
  qsort_steps; qsort_br_step
  rw [bv64_ofNat_sub_one hLimPos hLim64]
  rw [qsortConstOwn_eq] at h18
  exact Entails.trans (by sep_perm) (h18 cur' hsp)

end VerifiedLibraries.Musl
