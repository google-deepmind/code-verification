/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AllocMetaFast

import VerifiedLibraries.Mallocng.Proofs.AllocMetaGrow
import ProofLib.Arm64.V5
import VerifiedLibraries.Mallocng.Proofs.V5Helpers
import ProofLib.Arm64.Sep.Tactics

/-!
# Top-Level ProofLib V5 Verification of `__malloc_alloc_meta` (`AllocMeta`)

Combines:
- `AllocMetaV4` (kernel-checked Cert 1 + Cert 2 for `malloc_alloc_metaAtom`, 37 L2 blocks),
- `AllocMetaFast` (`allocMetaSpec`, `allocMetaProg`, `allocMetaProgLinked_core`, epilogue,
  `avail_meta` tail carve, `free_meta_head` ring pop),
- `AllocMetaSlow` / `AllocMetaMmap` / `AllocMetaGrow` (`mprotect` unsealing, `SYS_brk` + guard
  `mmap`, anonymous `PROT_NONE` `mmap` fallback),
- V5 `AT_RANDOM` `auxv` scan & `secret` initialization (`Blocks 5..11`) and top-level dispatch
  (`Blocks 0, 1, 28`),

to prove all `AbiCallOk` theorems (`malloc_alloc_meta_{fast_,}{core_,}{atom,sym}_ok{,_at}` and
`@[fn_spec "__malloc_alloc_meta"] malloc_alloc_meta_sym_ok`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable VerifiedLibraries.Mallocng.V5Helpers

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5

/-! ## 1. Auxiliary Lemmas (`allocaRes`, `initSecret`, `auxv`) -/

private theorem encodeAuxvPairs_length (pairs : List (BitVec 64 × BitVec 64)) :
    (encodeAuxvPairs pairs).length = (pairs.length + 1) * 16 := by
  induction pairs with
  | nil => simp [encodeAuxvPairs]
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [encodeAuxvPairs, List.length_append, length_leBytes64, List.length_cons, ih]
    omega

private theorem allocMetaV4_allocaRes_eq (ab : AllocaId → BitVec 64) :
    allocaRes allocMetaV4L2.allocas ab =
      (⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗ emp) :=
  allocaRes_singleton { size := 8, align := 8 } ab

private theorem allocMetaV4_alloca_reclaim_u64 (ab : AllocaId → BitVec 64) (v : BitVec 64) :
    (⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToU64 (ab 0) .full v ∗ emp) ⊢
      |==> allocaRes allocMetaV4L2.allocas ab := by
  unfold ptsToU64
  rw [allocMetaV4_allocaRes_eq]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
    (stackFrame_ptsTo_to_uninit_len (length_leBytes64 v)))) ?_
  exact Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) (bupd_frame_l _ _)

private theorem ptsTo_pair64_split_dq (addr : BitVec 64) (dq : Dfrac) (a b : BitVec 64) :
    ptsTo addr dq (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 addr dq a ∗ ptsToU64 (addr + 8#64) dq b) := by
  have hl1 : (leBytes64 a).length = 8 := length_leBytes64 a
  have hl2 : (leBytes64 b).length = 8 := length_leBytes64 b
  have happ := ptsTo_append (addr := addr) (dq := dq) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by rw [hl1, hl2]; decide)
  rw [hl1] at happ
  exact happ

private theorem allocMetaV4_post_of_initSecret
    {vg : VaGranularity} {pl : LinkPlacement}
    {st : Pure.MallocngState} {sec : BitVec 64}
    {physBudget slotsBudget : Nat} {ab : AllocaId → BitVec 64}
    (rets : List Val) :
    allocMetaV4Post vg pl (Pure.initSecret st sec) physBudget slotsBudget false ab rets ⊢
      allocMetaV4Post vg pl st physBudget slotsBudget false ab rets := by
  unfold allocMetaV4Post allocMetaV4PostVal
  cases rets with
  | nil => exact Entails.refl _
  | cons v vs =>
    cases v with
    | int w m =>
      cases w with
      | w64 =>
        cases vs with
        | nil =>
          apply bupd_mono
          apply sepConj_mono_right
          apply sepExists_elim; intro st'
          apply sepExists_elim; intro pb'
          apply sepExists_elim; intro sb'
          refine Entails.trans ?_ (sepExists_intro _ st')
          refine Entails.trans ?_ (sepExists_intro _ pb')
          refine Entails.trans ?_ (sepExists_intro _ sb')
          refine pure_sepConj_elim_left ?_
          rintro ⟨hpost, h1, h2, h3, h4, h5⟩
          refine pure_sepConj_intro_left ⟨Pure.AllocMetaPostPure_of_initSecret hpost, h1, h2, h3, h4, h5⟩ ?_
          refine pure_sepConj_elim_left ?_
          intro hstep
          refine pure_sepConj_intro_left ?_ (Entails.refl _)
          dsimp only [AllocMetaStepOutcome, Pure.initSecret] at hstep ⊢
          exact hstep
        | cons _ _ => exact Entails.refl _
      | _ => exact Entails.refl _
    | _ => exact Entails.refl _

/-- Opaque bundle of `allocMetaStateSepAt` atoms untouched by `initSecret` (when `metaAreas = []`). -/
private def allocMetaInitFrameSep (vg : VaGranularity) (pl : LinkPlacement) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) : SepProp :=
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
  ptsToU64 (ctxAddr + 0x10#64) .full (st.freeMetaRing.headD 0#64) ∗
  ptsTo (ctxAddr + 0x18#64) .full
    (leBytes64 st.availMeta ++ leBytes64 (BitVec.ofNat 64 st.availMetaCount)) ∗
  ptsTo (ctxAddr + 0x28#64) .full
    (leBytes64 (BitVec.ofNat 64 st.availMetaAreas) ++ leBytes64 (BitVec.ofNat 64 st.metaAllocShift)) ∗
  ptsToU64 (ctxAddr + 0x38#64) .full st.metaAreaHead ∗
  ptsToU64 (ctxAddr + 0x40#64) .full st.metaAreaTail ∗
  ptsToU64 (ctxAddr + 0x48#64) .full st.availMetaAreaBrk ∗
  mallocCtxArraysSep ctxAddr st ∗
  ptsToU64 (ctxAddr + 0x398#64) .full st.ctxBrk ∗
  brkOwn st.brkStart st.brkCur ∗
  ErrnoOwn ∗
  protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
  sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
  physMem physBudget ∗
  vaSlotsAt vg slotsBudget

private theorem allocMetaStateSep_eq_initFrame (vg : VaGranularity) (pl : LinkPlacement)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat) (hma : st.metaAreas = []) :
    allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (ptsToU64 (pl.atomAddr malloc_contextAtomId) .full st.secret ∗
        ptsToU32 (pl.atomAddr malloc_contextAtomId + 0x08#64) .full (BitVec.ofNat 32 st.initDone) ∗
        allocMetaInitFrameSep vg pl st physBudget slotsBudget) := by
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  unfold allocMetaStateSepAt allocMetaInitFrameSep
  rw [mallocCtxSep_eq_arrays, hmca, hma]
  dsimp only [sepList]; simp only [emp_sepConj]; sep_perm

private theorem allocMetaInitFrameSep_initSecret (vg : VaGranularity) (pl : LinkPlacement)
    (st : Pure.MallocngState) (secVal : BitVec 64) (physBudget slotsBudget : Nat) :
    allocMetaInitFrameSep vg pl (Pure.initSecret st secVal) physBudget slotsBudget =
      allocMetaInitFrameSep vg pl st physBudget slotsBudget := by
  unfold allocMetaInitFrameSep; dsimp only
  rw [mallocCtxArraysSep_congr _ (st := st) (st' := Pure.initSecret st secVal)
    rfl rfl rfl rfl rfl rfl]
  dsimp only [Pure.initSecret]

attribute [irreducible] allocMetaInitFrameSep

/-! ## 2. V4 Blocks 1 & 28 (`0x1c`, `0x25c`): Post-Init Dispatch -/

/-- Block 1 (`0x1c`) and Block 28 (`0x25c`): dispatches `free_meta_head` ring pop (`Block 2`),
    `avail_meta_count` carve (`Block 29`), or slow path (`Block 13`, impossible if `fastOnly`). -/
private theorem allocMetaV4_blk1
    {vg : VaGranularity} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {st : Pure.MallocngState} {physBudget slotsBudget : Nat} {fastOnly : Bool} {A : SepProp}
    (hA : A ⊢ |==> allocaRes allocMetaV4L2.allocas ab)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (hmode : if fastOnly then st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount
             else 16384 ≤ physBudget ∧ 4 ≤ slotsBudget ∧ metaShiftGuardAt vg st 0) :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    let ctxPage := ctxAddr &&& 0xfffffffffffff000#64
    (effErased ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
      allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ A) ⊢
      (allocMetaBlkCtx vg pl cfg onExit st physBudget slotsBudget fastOnly ab).wpBlk 1
        [.int .w64 ctxPage] := by
  intro ctxAddr ctxPage
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  have hpage : ctxPage + (pl.atomAddr malloc_contextAtomId &&& 0x0000000000000fff#64) = ctxAddr :=
    bv64_page_add_lo12 ctxAddr
  have h20 : (0x18#64 : BitVec 64) + 8#64 = 0x20#64 := rfl
  unfold allocMetaStateSepAt
  rw [hmca, mallocCtxSep_eq_arrays, ptsTo_pair64_split_off (off := 0x18#64), h20]
  dsimp only [MidBlockCtx.wpBlk, allocMetaBlkCtx]
  prog_steps_block
  simp only [progArch_symAddr_allocMeta10]
  rw [hpage]
  prog_steps_block
  cases hr : st.freeMetaRing with
  | cons m rest =>
    have hm_ne0 : m ≠ 0#64 :=
      (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m (by rw [hr]; simp)).1
    have hbeq : (m == 0#64) = false := beq_false_of_ne hm_ne0
    simp only [List.headD, hbeq, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans ?_
      (allocMetaV4_blk2 (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
        (fastOnly := fastOnly) hA hinv hinit hr hphys_cap)
    unfold allocMetaStateSepAt
    rw [hmca, mallocCtxSep_eq_arrays, ptsTo_pair64_split_off (off := 0x18#64), h20, hr]
    dsimp only [List.headD]
    sep_frame
  | nil =>
    simp only [List.headD, beq_self_eq_true, ↓reduceIte]
    -- Block 28 (`0x25c`): check `avail_meta_count`
    prog_steps_block
    cases hc : st.availMetaCount with
    | zero =>
      prog_branch_true by simp
      cases fastOnly with
      | true =>
        simp only [↓reduceIte, hr, hc] at hmode
        rcases hmode with hne | hlt
        · exact absurd rfl hne
        · exact absurd hlt (Nat.lt_irrefl 0)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hmode
        rcases hmode with ⟨hphys_ge, hslots_ge, hmguard⟩
        refine Entails.trans ?_
          (allocMetaV4_blk13 (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
            hA hinv hinit hr hc hphys_ge hslots_ge hphys_cap hmguard)
        unfold allocMetaStateSepAt
        rw [hmca, mallocCtxSep_eq_arrays, ptsTo_pair64_split_off (off := 0x18#64), h20, hr, hc]
        dsimp only [List.headD]
        sep_perm
    | succ k =>
      have hav_pos : 0 < st.availMetaCount := by omega
      have hle101 : st.availMetaCount ≤ 101 := hinv.2.2.1
      have hne0 : BitVec.ofNat 64 (k + 1) ≠ 0#64 := by
        intro hz
        have hn : (BitVec.ofNat 64 (k + 1)).toNat = 0 := by rw [hz]; rfl
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hn
        omega
      have hbeq : (BitVec.ofNat 64 (k + 1) == 0#64) = false := beq_false_of_ne hne0
      prog_branch_false by exact hbeq
      rw [← hc]
      refine Entails.trans ?_
        (allocMetaV4_blk29 (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
          (fastOnly := fastOnly) hA hinv hinit hr hav_pos hphys_cap)
      unfold allocMetaStateSepAt
      rw [hmca, mallocCtxSep_eq_arrays, ptsTo_pair64_split_off (off := 0x18#64), h20, hr]
      dsimp only [List.headD]
      sep_frame

/-! ## 3. V4 Blocks 5..11 (`0x5c .. 0xd8`): `AT_RANDOM` `auxv` Scan & Secret Initialization -/

/-- Induction over remaining `auxv` pairs `rem` at Block 8 (`0xac`), covering Blocks 8, 9, 10,
    6 (`memcpy`), 7, and terminating at Block 11 (`0xc0`) -> Block 1 (`0x1c`). -/
private theorem allocMetaV4_auxv_loop
    {vg : VaGranularity} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {auxvPtr randPtr : BitVec 64} {rand16 : List (BitVec 8)}
    {st : Pure.MallocngState} {physBudget slotsBudget : Nat}
    (hinv : Pure.MallocngStateInv st)
    (hinit0 : st.initDone = 0)
    (hphys_ge : 16384 ≤ physBudget)
    (hslots_ge : 4 ≤ slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (hmguard : metaShiftGuardAt vg st 0)
    (hrand_len : rand16.length = 16)
    (hrand_bnd : randPtr.toNat + 16 ≤ 2 ^ 64)
    (hab_bnd : (ab 0).toNat + 8 ≤ 2 ^ 64) :
    ∀ (rem : List (BitVec 64 × BitVec 64)) (off secVal : BitVec 64),
      (∀ p ∈ rem, p.1 ≠ 0#64) →
      (∀ p ∈ rem, p.1 = 25#64 → p.2 = randPtr) →
      (auxvPtr + off).toNat = auxvPtr.toNat + off.toNat →
      (auxvPtr + off).toNat + (rem.length + 1) * 16 ≤ 2 ^ 64 →
      let ctxAddr := pl.atomAddr malloc_contextAtomId
      let ctxPage := ctxAddr &&& 0xfffffffffffff000#64
      (effErased ∗
        ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
        ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
        ptsTo (auxvPtr + off) .discarded (encodeAuxvPairs rem) ∗
        ptsTo randPtr .discarded rand16 ∗
        ptsToU64 (ab 0) .full secVal ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget) ⊢
        (allocMetaBlkCtx vg pl cfg onExit st physBudget slotsBudget false ab).wpBlk 8
          [.int .w64 auxvPtr, .int .w64 off, .int .w64 ctxPage,
            .int .w64 (ab 0), .int .w64 (pl.symAddr "__libc")] := by
  intro rem
  induction rem with
  | nil =>
    intro off secVal _ _ _ _ ctxAddr ctxPage
    have hpage : ctxPage + (pl.atomAddr malloc_contextAtomId &&& 0x0000000000000fff#64) = ctxAddr :=
      bv64_page_add_lo12 ctxAddr
    have hma_nil : st.metaAreas = [] := (Pure.initSecret_fields hinv hinit0).2.2.2.2.1
    dsimp only [encodeAuxvPairs]
    rw [ptsTo_pair64_split_dq, allocMetaStateSep_eq_initFrame vg pl st physBudget slotsBudget hma_nil]
    dsimp only [MidBlockCtx.wpBlk, allocMetaBlkCtx]
    prog_steps_block
    -- Block 11 (`0xc0`): load `secVal` from `[ab 0]`, store `[ctxAddr] := secVal`, `[ctxAddr + 8] := 1`
    prog_steps_block
    simp only [progArch_symAddr_allocMeta10]
    rw [hpage]
    prog_steps_block
    -- Transition to Block 1 in state `Pure.initSecret st secVal`, then weaken postcondition
    let st1 := Pure.initSecret st secVal
    have hinv1 : Pure.MallocngStateInv st1 := Pure.initSecret_inv hinv hinit0 secVal
    have hmguard1 : metaShiftGuardAt vg st1 0 :=
      metaShiftGuardAt_mono hmguard (by simp [st1, Pure.initSecret])
    have hA : (⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToU64 (ab 0) .full secVal ∗ emp) ⊢
        |==> allocaRes allocMetaV4L2.allocas ab :=
      allocMetaV4_alloca_reclaim_u64 ab secVal
    refine Entails.trans ?_
      (wpBlockTerm_mono
        (progArch arm64V4Arch .erased allocMetaProg (allocMetaEnvCtx vg pl) cfg onExit)
        .erased (allocMetaEnvCtx vg pl) cfg allocMetaV4L2 ab
        (fun vs => allocMetaV4_post_of_initSecret (sec := secVal) vs)
        (fun vs => allocMetaV4_post_of_initSecret (sec := secVal) vs)
        (fun _ _ h => h) 1 [.int .w64 ctxPage])
    refine Entails.trans ?_
      (allocMetaV4_blk1 (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
        (st := st1) (fastOnly := false) hA hinv1 rfl hphys_cap ⟨hphys_ge, hslots_ge, hmguard1⟩)
    rw [allocMetaStateSep_eq_initFrame vg pl st1 physBudget slotsBudget hma_nil,
      allocMetaInitFrameSep_initSecret]
    dsimp only [st1, Pure.initSecret]
    have _ := hab_bnd
    sep_frame
  | cons hd rest ih =>
    rcases hd with ⟨k, v⟩
    intro off secVal hnz hrand hoff_add hauxv_bnd ctxAddr ctxPage
    have hk_nz : k ≠ 0#64 := hnz (k, v) (.head _)
    have hnz_rest : ∀ p ∈ rest, p.1 ≠ 0#64 := fun p hp => hnz p (.tail _ hp)
    have hrand_rest : ∀ p ∈ rest, p.1 = 25#64 → p.2 = randPtr :=
      fun p hp => hrand p (.tail _ hp)
    have hsplit : ptsTo (auxvPtr + off) .discarded (encodeAuxvPairs ((k, v) :: rest)) =
        (ptsToU64 (auxvPtr + off) .discarded k ∗
          ptsToU64 ((auxvPtr + off) + 8#64) .discarded v ∗
          ptsTo ((auxvPtr + off) + 16#64) .discarded (encodeAuxvPairs rest)) := by
      change ptsTo (auxvPtr + off) .discarded ((leBytes64 k ++ leBytes64 v) ++ encodeAuxvPairs rest) = _
      have hlen1 : (leBytes64 k ++ leBytes64 v).length = 16 := by
        rw [List.length_append, length_leBytes64, length_leBytes64]
      have hlen2 : (encodeAuxvPairs rest).length = (rest.length + 1) * 16 :=
        encodeAuxvPairs_length rest
      have happ := ptsTo_append (addr := auxvPtr + off) (dq := .discarded)
        (bs1 := leBytes64 k ++ leBytes64 v) (bs2 := encodeAuxvPairs rest)
        (by rw [hlen1, hlen2]; simp only [List.length_cons] at hauxv_bnd; omega)
      rw [hlen1, ptsTo_pair64_split_dq] at happ
      rw [happ, sepConj_assoc]
    have hoff16_add : (auxvPtr + (off + 16#64)).toNat = auxvPtr.toNat + (off + 16#64).toNat := by
      simp only [List.length_cons] at hauxv_bnd
      have hoff16 : (off + 16#64).toNat = off.toNat + 16 := by
        rw [BitVec.toNat_add]; change (off.toNat + 16) % 2 ^ 64 = _
        exact Nat.mod_eq_of_lt (by omega)
      have hcur16 : ((auxvPtr + off) + 16#64).toNat = (auxvPtr + off).toNat + 16 := by
        rw [BitVec.toNat_add]; change ((auxvPtr + off).toNat + 16) % 2 ^ 64 = _
        exact Nat.mod_eq_of_lt (by omega)
      rw [← BitVec.add_assoc, hcur16, hoff_add, hoff16, Nat.add_assoc]
    have hauxv_bnd_rest : (auxvPtr + (off + 16#64)).toNat + (rest.length + 1) * 16 ≤ 2 ^ 64 := by
      simp only [List.length_cons] at hauxv_bnd
      have hcur16 : ((auxvPtr + off) + 16#64).toNat = (auxvPtr + off).toNat + 16 := by
        rw [BitVec.toNat_add]; change ((auxvPtr + off).toNat + 16) % 2 ^ 64 = _
        exact Nat.mod_eq_of_lt (by omega)
      rw [← BitVec.add_assoc, hcur16]; omega
    rw [hsplit, BitVec.add_assoc auxvPtr off 16#64]
    -- Block 8 (`0xac`): load `k`, compare `k == 25` and `k == 0`
    dsimp only [MidBlockCtx.wpBlk, allocMetaBlkCtx]
    prog_steps_block
    prog_branch_false by exact beq_false_of_ne hk_nz
    -- Block 9 (`0xb8`): branch on `k == 25`
    prog_steps_block
    by_cases hk25 : k = 25#64
    · -- `k == 25#64` (`AT_RANDOM`): Block 10 -> Block 6 (`memcpy`) -> Block 7 -> Block 8
      have hv_eq : v = randPtr := hrand (k, v) (.head _) hk25
      subst hk25; subst v
      prog_branch_true by simp
      -- Block 10 (`0xbc`) -> Block 6 (`0x8c`): load `v = randPtr`, stop at `memcpy`
      prog_steps_block
      prog_steps_block
      have hrand_split : ptsTo randPtr .discarded rand16 =
          (ptsTo randPtr .discarded (rand16.take 8) ∗
            ptsTo (randPtr + 8#64) .discarded (rand16.drop 8)) := by
        have ht : (rand16.take 8).length = 8 := by simp [hrand_len]
        have hd : (rand16.drop 8).length = 8 := by simp [hrand_len]
        conv => lhs; rw [← List.take_append_drop 8 rand16]
        have happ := ptsTo_append (addr := randPtr) (dq := .discarded)
          (bs1 := rand16.take 8) (bs2 := rand16.drop 8) (by omega)
        rw [ht] at happ; exact happ
      have hdrop_len : (rand16.drop 8).length = 8 := by simp [hrand_len]
      have hr8_le : (randPtr + 8#64).toNat ≤ 2 ^ 64 - 8 := by
        rw [BitVec.toNat_add]; change (randPtr.toNat + 8) % 2 ^ 64 ≤ 2 ^ 64 - 8
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hsec_bytes : rand16.drop 8 = leBytes64 (word64OfBytesLE rand16 8) := by
        rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
        exact (List.take_of_length_le (by omega)).symm
      rw [hrand_split]
      have hCallMemcpy : (allocMetaEnvCtx vg pl).calls 0 ccId3_1
          (ofAbiSpec1 ccId3_1 cc3_1 (memcpySpec .discarded (leBytes64 secVal) (rand16.drop 8))) :=
        Or.inl ⟨rfl, rfl, .discarded, leBytes64 secVal, rand16.drop 8, rfl⟩
      refine allocMeta_call_ext_1
        (F := ptsToU64 ((auxvPtr + off) + 8#64) .discarded randPtr ∗
          ptsToU64 (auxvPtr + off) .discarded 25#64 ∗
          effErased ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
          ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
          ptsTo (auxvPtr + (off + 16#64)) .discarded (encodeAuxvPairs rest) ∗
          ptsTo randPtr .discarded (rand16.take 8) ∗
          allocMetaStateSepAt vg pl st physBudget slotsBudget)
        (QPost := fun _ =>
          ptsTo (ab 0) .full (rand16.drop 8) ∗ ptsTo (randPtr + 8#64) .discarded (rand16.drop 8))
        rfl hCallMemcpy ?_ ?_ ofAbiSpec1_postOther ?_
      · dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        unfold ofAbiSpec1; dsimp only
        rw [writeCallConvLocs_cc3_1]; unfold memcpySpec ptsToU64; dsimp only
        have hcond : (leBytes64 secVal).length = (8#64 : BitVec 64).toNat ∧
            (rand16.drop 8).length = (8#64 : BitVec 64).toNat ∧
            (ab 0).toNat ≤ 2 ^ 64 - (8#64 : BitVec 64).toNat ∧
            (randPtr + 8#64).toNat ≤ 2 ^ 64 - (8#64 : BitVec 64).toNat := by
          have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
          rw [h8]
          exact ⟨length_leBytes64 secVal, hdrop_len, by omega, hr8_le⟩
        have _ := hcond; sep_frame
      · intro rv
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        unfold ofAbiSpec1; dsimp only
        rw [writeCallConvLocs_cc3_1]; unfold memcpySpec; dsimp only; sep_frame
      · intro _rv
        prog_steps_block
        -- Block 7 (`0xa8`): `off := off + 16` -> Block 8
        prog_steps_block
        refine Entails.trans ?_
          (ih (off + 16#64) (word64OfBytesLE rand16 8) hnz_rest hrand_rest hoff16_add hauxv_bnd_rest)
        rw [hrand_split, hsec_bytes]; unfold ptsToU64; sep_frame
    · -- `k ≠ 25#64`: Block 7 -> Block 8
      prog_branch_false by exact beq_false_of_ne hk25
      prog_steps_block
      refine Entails.trans ?_
        (ih (off + 16#64) secVal hnz_rest hrand_rest hoff16_add hauxv_bnd_rest)
      sep_frame

/-- Block 5 (`0x5c`): initializes the 8B stack slot `ab 0`, loads `auxvPtr` from `[__libc + 8]`,
    and enters `allocMetaV4_auxv_loop` at Block 8 (`0xac`). -/
private theorem allocMetaV4_blk5
    {vg : VaGranularity} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {auxvPtr randPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {st : Pure.MallocngState} {physBudget slotsBudget : Nat}
    (hinv : Pure.MallocngStateInv st)
    (hinit0 : st.initDone = 0)
    (hphys_ge : 16384 ≤ physBudget)
    (hslots_ge : 4 ≤ slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (hmguard : metaShiftGuardAt vg st 0) :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    let ctxPage := ctxAddr &&& 0xfffffffffffff000#64
    (effErased ∗
      MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr pairs randPtr rand16 secureByte ∗
      allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
      allocaRes allocMetaV4L2.allocas ab) ⊢
      (allocMetaBlkCtx vg pl cfg onExit st physBudget slotsBudget false ab).wpBlk 5
        [.int .w64 ctxPage] := by
  intro ctxAddr ctxPage
  rw [allocMetaV4_allocaRes_eq]
  unfold MallocngLibcAuxvCtx LibcPostInitCtx
  refine Entails.trans (Q :=
      ⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧ (∀ p ∈ pairs, p.1 = 25#64 → p.2 = randPtr) ∧
        auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 ∧
        rand16.length = 16 ∧ randPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
      ⌜(ab 0).toNat + 8 ≤ 2 ^ 64⌝ ∗
      (effErased ∗
        ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
        ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
        ptsTo auxvPtr .discarded (encodeAuxvPairs pairs) ∗
        ptsTo randPtr .discarded rand16 ∗
        ptsToUninit (ab 0) 8 ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget))
    (by sep_frame) ?_
  apply pure_sepConj_elim_left
  rintro ⟨hnz, hrand, hauxv_bnd, hrand_len, hrand_bnd⟩
  apply pure_sepConj_elim_left; intro hab_bnd
  dsimp only [MidBlockCtx.wpBlk, allocMetaBlkCtx]
  prog_steps_block
  let sec0 := ab 0 * bvInsertBits 16 16 20077#64 16838#64
  have hoff0_add : (auxvPtr + 0#64).toNat = auxvPtr.toNat + (0#64 : BitVec 64).toNat := by
    rw [BitVec.add_zero]; rfl
  have hauxv_bnd0 : (auxvPtr + 0#64).toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 := by
    rw [BitVec.add_zero]; exact hauxv_bnd
  refine Entails.trans ?_
    (allocMetaV4_auxv_loop (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
      hinv hinit0 hphys_ge hslots_ge hphys_cap hmguard hrand_len hrand_bnd hab_bnd
      pairs 0#64 sec0 hnz hrand hoff0_add hauxv_bnd0)
  rw [BitVec.add_zero]
  sep_frame

/-! ## 4. V5 Entry Block 0 (`0x000`) & Unified Core `AbiCallOk` -/

private theorem allocMetaV4_entry
    {vg : VaGranularity} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {auxvPtr randPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {st : Pure.MallocngState} {physBudget slotsBudget : Nat} {fastOnly : Bool} :
    (effErased ∗
      (MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr pairs randPtr rand16 secureByte ∗
        (allocMetaSpecAt vg pl st physBudget slotsBudget fastOnly).pre default) ∗
      allocaRes allocMetaV4L2.allocas ab) ⊢
      (allocMetaBlkCtx vg pl cfg onExit st physBudget slotsBudget fastOnly ab).wpFn [] := by
  dsimp only [allocMetaSpecAt]
  have hpre_split :
      (effErased ∗
        (MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr pairs randPtr rand16 secureByte ∗
          ((match fastOnly with
            | false =>
              ⌜Pure.MallocngStateInv st ∧ 16384 ≤ physBudget ∧ 4 ≤ slotsBudget ∧
                4096 * st.metaAreas.length +
                  (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg ∧
                metaShiftGuardAt vg st 0⌝
            | true =>
              ⌜Pure.MallocngStateInv st ∧ (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
                4096 * st.metaAreas.length +
                  (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg⌝) ∗
            allocMetaStateSepAt vg pl st physBudget slotsBudget)) ∗
        allocaRes allocMetaV4L2.allocas ab) ⊢
      (⌜Pure.MallocngStateInv st ∧
          4096 * st.metaAreas.length +
            (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg ∧
          (if fastOnly then st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount
           else 16384 ≤ physBudget ∧ 4 ≤ slotsBudget ∧ metaShiftGuardAt vg st 0)⌝ ∗
        (effErased ∗
          MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr pairs randPtr rand16 secureByte ∗
          allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
          allocaRes allocMetaV4L2.allocas ab)) := by
    cases fastOnly with
    | false =>
      dsimp only
      refine Entails.trans (Q :=
          ⌜Pure.MallocngStateInv st ∧ 16384 ≤ physBudget ∧ 4 ≤ slotsBudget ∧
            4096 * st.metaAreas.length +
              (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg ∧
            metaShiftGuardAt vg st 0⌝ ∗
          (effErased ∗
            MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr pairs randPtr rand16 secureByte ∗
            allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
            allocaRes allocMetaV4L2.allocas ab)) (by sep_perm) ?_
      refine pure_sepConj_elim_left ?_
      rintro ⟨h1, h2, h3, h4, h5⟩
      exact pure_sepConj_intro_left ⟨h1, h4, h2, h3, h5⟩ (Entails.refl _)
    | true =>
      dsimp only
      refine Entails.trans (Q :=
          ⌜Pure.MallocngStateInv st ∧ (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
            4096 * st.metaAreas.length +
              (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg⌝ ∗
          (effErased ∗
            MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr pairs randPtr rand16 secureByte ∗
            allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
            allocaRes allocMetaV4L2.allocas ab)) (by sep_perm) ?_
      refine pure_sepConj_elim_left ?_
      rintro ⟨h1, h2, h3⟩
      exact pure_sepConj_intro_left ⟨h1, h3, h2⟩ (Entails.refl _)
  refine Entails.trans hpre_split ?_
  apply pure_sepConj_elim_left
  rintro ⟨hinv, hphys_cap, hmode⟩
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  let ctxPage := ctxAddr &&& 0xfffffffffffff000#64
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  unfold allocMetaStateSepAt
  rw [hmca, mallocCtxSep_eq_arrays]
  dsimp only [MidBlockCtx.wpFn, wpFnTerm, allocMetaBlkCtx]
  prog_steps_block
  have hle1 : st.initDone ≤ 1 := hinv.1
  cases hi : st.initDone with
  | zero =>
    prog_branch_true by simp
    cases fastOnly with
    | true =>
      exfalso
      rcases Pure.initSecret_fields hinv hi with ⟨hr0, hav0, _⟩
      simp only [↓reduceIte, hr0, hav0] at hmode
      rcases hmode with hne | hlt
      · exact hne rfl
      · exact Nat.lt_irrefl 0 hlt
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hmode
      rcases hmode with ⟨hphys_ge, hslots_ge, hmguard⟩
      refine Entails.trans ?_
        (allocMetaV4_blk5 (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
          (auxvPtr := auxvPtr) (randPtr := randPtr) (pairs := pairs) (rand16 := rand16)
          (secureByte := secureByte) hinv hi hphys_ge hslots_ge hphys_cap hmguard)
      unfold allocMetaStateSepAt
      rw [hmca, mallocCtxSep_eq_arrays, hi]
      sep_perm
  | succ k =>
    have hk0 : k = 0 := by omega
    subst hk0
    have hinit1 : st.initDone = 1 := hi
    prog_branch_false by decide
    refine Entails.trans ?_
      (allocMetaV4_blk1 (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
        (fastOnly := fastOnly) (bupd_intro _) hinv hinit1 hphys_cap hmode)
    have hpg4k : MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr pairs randPtr rand16 secureByte ⊢
        ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 := by
      unfold MallocngLibcAuxvCtx LibcPostInitCtx; sep_frame
    unfold allocMetaStateSepAt
    rw [hmca, mallocCtxSep_eq_arrays, hi]
    refine Entails.trans (Q := MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr pairs randPtr rand16 secureByte ∗ _)
      (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ hpg4k) ?_
    sep_perm

private theorem malloc_alloc_meta_core_atom_ok_at_gen {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat) (fastOnly : Bool)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.atomAddr malloc_alloc_metaAtom.id)
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaSpecAt vg pl st physBudget slotsBudget fastOnly) := by
  let spec : V4CallSpec SepProp :=
    { cc := ccId0_1
      pre := fun args => ⌜args = []⌝ ∗ (allocMetaSpecAt vg pl st physBudget slotsBudget fastOnly).pre default
      post := fun _ rets => allocMetaV4PostVal vg pl st physBudget slotsBudget fastOnly rets }
  have hOk := abiCallOk_of_wpProgCall_withTpidr_eff
    (sym := allocMetaSym) (ccId := ccId0_1) (cc := cc0_1) (spec := spec)
    (allocMetaProgLinked_core deps auxvPtr pairs randPtr rand16 secureByte hpl)
    rfl (callConvToCallSig?_cc0_1 144)
    (fun args => by
      dsimp only [spec, allocMetaSpecAt]; unfold allocMetaStateSepAt
      refine Entails.trans (Q := ErrnoOwn ∗ _) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ errnoOwn_dup_tpidr) ?_
      rw [sepExists_sepConj_left]
      exact sepExists_elim fun tp => Entails.trans (by sep_perm) (sepExists_intro _ tp))
    (fun tp args => by
      dsimp only [spec]
      refine Entails.trans (Q := ⌜args = []⌝ ∗ _) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hArgs => ?_
      subst hArgs
      have hPers : MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ⊢
          MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr pairs randPtr rand16 secureByte := by
        unfold MallocngCoreCodeRodataCtx; sep_frame
      refine Entails.trans (Q := effErased ∗ (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
        (allocMetaSpecAt vg pl st physBudget slotsBudget fastOnly).pre default)) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hPers)) ?_
      prog_inline
      intro ab _hab
      dsimp only [allocMetaMidFn]
      change (_ ∗ midAllocaRes arm64V4Arch.logic allocMetaV4L2.allocas ab) ⊢ _
      rw [midAllocaRes_arm64_eq]
      refine Entails.trans ?_
        (allocMetaV4_entry (vg := vg) (pl := pl) (cfg := { tlsBase := tp }) (ab := ab)
          (auxvPtr := auxvPtr) (randPtr := randPtr) (pairs := pairs) (rand16 := rand16)
          (secureByte := secureByte) (fastOnly := fastOnly))
      sep_perm)
  exact AbiCallOk.conseq (Nat.le_refl 144)
    (fun _rb => by
      dsimp only [V4CallSpec.toAbiSpec, spec, readCallConvArgs, cc0_1, CallConv.argLocs]
      exact pure_sepConj_intro_left rfl (Entails.refl _))
    (fun _rb rb' => by
      dsimp only [V4CallSpec.toAbiSpec, spec, readCallConvRets, cc0_1, CallConv.retLocs,
        allocMetaV4PostVal, allocMetaSpecAt]
      exact Entails.refl _)
    hOk

/-! ## 5. Public Top-Level `AbiCallOk` Theorems & `@[fn_spec "__malloc_alloc_meta"]` -/

public section

/-- Granularity-parameterized core (non-`mremap`, non-`realloc`) `AbiCallOk` proof for
    `malloc_alloc_metaAtom`. -/
theorem malloc_alloc_meta_core_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.atomAddr malloc_alloc_metaAtom.id)
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaSpecAt vg pl st physBudget slotsBudget) :=
  malloc_alloc_meta_core_atom_ok_at_gen deps auxvPtr pairs randPtr rand16 secureByte
    st physBudget slotsBudget false hpl

/-- Granularity-parameterized `AbiCallOk` proof for `malloc_alloc_metaAtom`. -/
theorem malloc_alloc_meta_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.atomAddr malloc_alloc_metaAtom.id)
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaSpecAt vg pl st physBudget slotsBudget) :=
  AbiCallOk.mono_ctx
    (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (malloc_alloc_meta_core_atom_ok_at deps.toCore auxvPtr pairs randPtr rand16 secureByte
      st physBudget slotsBudget hpl)

theorem malloc_alloc_meta_core_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__malloc_alloc_meta")
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaSpecAt vg pl st physBudget slotsBudget) := by
  rw [hpl.sym_alloc_meta]
  exact malloc_alloc_meta_core_atom_ok_at deps auxvPtr pairs randPtr rand16 secureByte
    st physBudget slotsBudget hpl

theorem malloc_alloc_meta_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__malloc_alloc_meta")
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaSpecAt vg pl st physBudget slotsBudget) := by
  rw [hpl.sym_alloc_meta]
  exact malloc_alloc_meta_atom_ok_at deps auxvPtr pairs randPtr rand16 secureByte
    st physBudget slotsBudget hpl

/-- Top-level `AbiCallOk` proof for `malloc_alloc_metaAtom` (`__malloc_alloc_meta`, `760` B). -/
theorem malloc_alloc_meta_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.atomAddr malloc_alloc_metaAtom.id)
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaSpec pl st physBudget slotsBudget) := by
  simpa [allocMetaSpecAt_gib64] using
    malloc_alloc_meta_atom_ok_at (vg := .gib64) deps.toAtGib64 auxvPtr pairs randPtr rand16
      secureByte st physBudget slotsBudget hpl

/-- Symbol-level `@[fn_spec "__malloc_alloc_meta"]` theorem for `__malloc_alloc_meta`. -/
@[fn_spec "__malloc_alloc_meta"]
theorem malloc_alloc_meta_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__malloc_alloc_meta")
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaSpec pl st physBudget slotsBudget) := by
  rw [hpl.sym_alloc_meta]
  exact malloc_alloc_meta_atom_ok deps auxvPtr pairs randPtr rand16 secureByte
    st physBudget slotsBudget hpl

/-- Granularity-parameterized core fast-only (`freeMetaRing ≠ [] ∨ 0 < availMetaCount`)
    `AbiCallOk` for `__malloc_alloc_meta`, requiring zero `physMem` and zero `vaSlots` reserve
    (`physBudget' = physBudget`, `slotsBudget' = slotsBudget`). -/
theorem malloc_alloc_meta_fast_core_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.atomAddr malloc_alloc_metaAtom.id)
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaFastSpecAt vg pl st physBudget slotsBudget) :=
  malloc_alloc_meta_core_atom_ok_at_gen deps auxvPtr pairs randPtr rand16 secureByte
    st physBudget slotsBudget true hpl

/-- Granularity-parameterized fast-only (`freeMetaRing ≠ [] ∨ 0 < availMetaCount`) `AbiCallOk`
    for `__malloc_alloc_meta`, requiring zero `physMem` and zero `vaSlots` reserve
    (`physBudget' = physBudget`, `slotsBudget' = slotsBudget`). -/
theorem malloc_alloc_meta_fast_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.atomAddr malloc_alloc_metaAtom.id)
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaFastSpecAt vg pl st physBudget slotsBudget) :=
  AbiCallOk.mono_ctx
    (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (malloc_alloc_meta_fast_core_atom_ok_at deps.toCore auxvPtr pairs randPtr rand16 secureByte
      st physBudget slotsBudget hpl)

/-- Granularity-parameterized core symbol-level fast-only `AbiCallOk` for `__malloc_alloc_meta`. -/
theorem malloc_alloc_meta_fast_core_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__malloc_alloc_meta")
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaFastSpecAt vg pl st physBudget slotsBudget) := by
  rw [hpl.sym_alloc_meta]
  exact malloc_alloc_meta_fast_core_atom_ok_at deps auxvPtr pairs randPtr rand16 secureByte
    st physBudget slotsBudget hpl

/-- Fast-only (`freeMetaRing ≠ [] ∨ 0 < availMetaCount`) `AbiCallOk` for `__malloc_alloc_meta`,
    requiring zero `physMem` and zero `vaSlots` reserve (`physBudget' = physBudget`,
    `slotsBudget' = slotsBudget`). -/
theorem malloc_alloc_meta_fast_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.atomAddr malloc_alloc_metaAtom.id)
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaFastSpec pl st physBudget slotsBudget) := by
  simpa [allocMetaFastSpecAt, allocMetaFastSpec, allocMetaSpecAt_gib64] using
    malloc_alloc_meta_fast_atom_ok_at (vg := .gib64) deps.toAtGib64
      auxvPtr pairs randPtr rand16 secureByte st physBudget slotsBudget hpl

/-- Granularity-parameterized symbol-level fast-only `AbiCallOk` for `__malloc_alloc_meta`. -/
theorem malloc_alloc_meta_fast_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__malloc_alloc_meta")
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaFastSpecAt vg pl st physBudget slotsBudget) := by
  rw [hpl.sym_alloc_meta]
  exact malloc_alloc_meta_fast_atom_ok_at deps auxvPtr pairs randPtr rand16 secureByte
    st physBudget slotsBudget hpl

/-- Symbol-level fast-only `AbiCallOk` for `__malloc_alloc_meta` (`0` `physMem`, `0` `vaSlots`). -/
theorem malloc_alloc_meta_fast_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__malloc_alloc_meta")
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaFastSpec pl st physBudget slotsBudget) := by
  rw [hpl.sym_alloc_meta]
  exact malloc_alloc_meta_fast_atom_ok deps auxvPtr pairs randPtr rand16 secureByte
    st physBudget slotsBudget hpl

end

end VerifiedLibraries.Mallocng
