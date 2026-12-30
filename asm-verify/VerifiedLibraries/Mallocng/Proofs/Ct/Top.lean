/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Ct.Defs
public import VerifiedLibraries.Mallocng.Proofs.Ct.Step
public import VerifiedLibraries.Mallocng.Proofs.Ct.FreeNull
public import VerifiedLibraries.Mallocng.Proofs.Ct.ExclLoop
public import VerifiedLibraries.Mallocng.Proofs.Ct.MallocDelta
public import VerifiedLibraries.Mallocng.Proofs.Ct.FreeFastDelta
public import VerifiedLibraries.Mallocng.Proofs.Ct.MallocPreExcl
public import VerifiedLibraries.Mallocng.Proofs.Ct.MallocPostExcl
public import VerifiedLibraries.Mallocng.Proofs.Ct.FreeFast

import ProofLib.Arm64.Sep.Tactics

/-!
# Constant-Time `mallocng` Allocator Umbrella (`VerifiedLibraries.Mallocng.Proofs.Ct.Top`)

Opt-in umbrella re-exporting placement-generic (`CodeAtomLoaded` / `RODataAtomLoaded`, tolerant of
`ld.lld` `ADRP+ADD -> NOP+ADR` relaxation) strict-`FEAT_DIT` (`ReachesEffAt` / `ctTraceOwn` /
`ctCodeCtx`) and Track-2 erased (`Reaches`) contracts for musl `mallocng`:

- `free(NULL)` / `__libc_free(NULL)` and fast-path `__unlock` (`FreeNull.lean`):
  `freeNull_reachesEff_ct`, `libcFreeNull_reachesEff_ct`, `freeNull_erased_ok`,
  `unlockFast_m_ok`, `unlockFast_reachesEff_ct`, `unlockFast_erased_ok`,
  `freeNullCtDelta`, `libcFreeNullCtDelta`, `unlockFastCtDelta`.
- `alloc_slot` LL/SC CAS retry loop (`ExclLoop.lean`):
  `allocSlotExclTrace`, `allocSlot_exclLoop_stepReachesTrace`, `allocSlot_exclLoop_reaches`.
- Fast-path `malloc` / `__libc_malloc_impl` (`MallocDelta.lean`, `MallocPreExcl.lean`,
  `MallocPostExcl.lean`):
  `malloc_preExcl_reachesEff_ct`, `libcMallocImpl_preExcl_reachesEff_ct`, `malloc_preExcl_erased_ok`,
  `malloc_postExcl_reachesEff_ct`, `libcMallocImpl_postExcl_reachesEff_ct`,
  `malloc_postExcl_erased_ok`, and end-to-end 3-hop `malloc_fast_erased_ok` below.
- Fast-path `free` / `__libc_free` (`FreeFastDelta.lean`, `FreeFast.lean`):
  `libc_free_fast_ct`, `free_fast_reachesEff_ct`, `libc_free_fast_erased_ok`, `free_fast_erased_ok`,
  `libcFreeFastCtDelta`, `freeFastCtDelta`.

Consumers opt in via `import VerifiedLibraries.Mallocng.Proofs.Ct.Top` (intentionally omitted from
the bare `VerifiedLibraries.Mallocng` umbrella).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Proofs.Ct

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.Mallocng

/-- End-to-end Track-2 erased `Reaches` contract for fast-path `malloc(n)` (`16 ≤ n ≤ 131048`,
    `n % 8 = 0`), gluing `malloc_preExcl_erased_ok` + `allocSlot_exclLoop_reaches` +
    `malloc_postExcl_erased_ok` across the `alloc_slot` LL/SC CAS loop. -/
public theorem malloc_fast_erased_ok
    {onExit : ProcessOutcome → Prop} {F : SepProp}
    {pl : LinkPlacement} {arenaBase metaAddr group : BitVec 64}
    {n cap : Nat} {off : BitVec 8} {dq : Dfrac} {rb : MachineRegs}
    (hpl : MallocngCtPlacement pl)
    (hlo : 16 ≤ n) (hhi : n ≤ 131048) (hn8 : n % 8 = 0)
    (hx0 : rb.x0 = BitVec.ofNat 64 n)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : ctMallocStackNeed ≤ cap) :
    let sc := mallocngSizeClass n
    let rawPtr := allocRawPtr group n off
    Reaches onExit (pl.symAddr "malloc")
      (mallocngCtRawCtx pl ∗ regsOwn rb ∗
        allocEnvOwn pl arenaBase metaAddr group sc off dq ∗ StackAny rb.sp cap ∗ F)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        mallocngCtRawCtx pl ∗
        ptsToAny rawPtr n ∗
        allocHeldOwn pl arenaBase metaAddr group sc off n rawPtr dq ∗
        StackAny rb.sp cap ∗ F ∗
        (∃ₛ rbOut, ⌜GprMaskEq calleeSavedGprMask rb rbOut ∧
          rbOut.x0 = rawPtr ∧ rbOut.sp = rb.sp ∧ rbOut.x30 = rb.x30 ∧
          rbOut.simd = rb.simd⌝ ∗ regsOwn rbOut)) := by
  intro sc rawPtr
  -- Extract `cap ≤ rb.sp.toNat` and `AllocArenaValid` up front for the middle and post hops.
  have hcap_extract : StackAny rb.sp cap ⊢ ⌜cap ≤ rb.sp.toNat⌝ ∗ StackAny rb.sp cap := by
    unfold StackAny
    refine pure_sepConj_elim_left fun hle => ?_
    exact pure_sepConj_intro_left hle (pure_sepConj_intro_left hle Entails.rfl)
  have hval_extract : allocEnvOwn pl arenaBase metaAddr group sc off dq ⊢
      ⌜AllocArenaValid arenaBase metaAddr group sc⌝ ∗
        allocEnvOwn pl arenaBase metaAddr group sc off dq := by
    unfold allocEnvOwn
    refine pure_sepConj_elim_left fun hva => ?_
    exact pure_sepConj_intro_left hva (pure_sepConj_intro_left hva Entails.rfl)
  refine Reaches.mono_pre (P' :=
      ⌜cap ≤ rb.sp.toNat⌝ ∗ ⌜AllocArenaValid arenaBase metaAddr group sc⌝ ∗
      ((mallocngCtRawCtx pl ∗ regsOwn rb ∗
        allocEnvOwn pl arenaBase metaAddr group sc off dq ∗ StackAny rb.sp cap) ∗ F))
    (by
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono hval_extract (sepConj_mono_left _ hcap_extract)))) ?_
      sep_perm)
    (Reaches.pure_left fun hcap_sp => Reaches.pure_left fun hva => ?_)
  -- Hop 1: `malloc` -> `alloc_slot + 0x1cc`
  have hpre := (malloc_preExcl_erased_ok (onExit := onExit) (arenaBase := arenaBase)
    (metaAddr := metaAddr) (group := group) (off := off) (dq := dq) (cap := cap)
    hpl hlo hhi hx0 hsp hcap).frame F
  refine hpre.bind fun pc1 => ?_
  refine Reaches.mono_pre (P' :=
      ⌜pc1 = pl.atomAddr alloc_slotAtom.id + 0x1cc#64⌝ ∗
      ((∃ₛ rbExcl, ⌜AllocMallocExclRegs pl rb rbExcl metaAddr⌝ ∗ regsOwn rbExcl) ∗
        (mallocngCtRawCtx pl ∗
          allocEnvOwn pl arenaBase metaAddr group sc off dq ∗
          AllocMallocExclStack pl rb.sp rb metaAddr n ∗
          StackAny (rb.sp - 0xb0#64) (cap - ctMallocStackNeed) ∗ F)))
    (by sep_perm) (Reaches.pure_left fun hpc1 => ?_)
  subst hpc1
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun rbExcl => ?_
  refine Reaches.mono_pre (P' :=
      ⌜AllocMallocExclRegs pl rb rbExcl metaAddr⌝ ∗
      (mallocngCtRawCtx pl ∗ regsOwn rbExcl ∗
        allocEnvOwn pl arenaBase metaAddr group sc off dq ∗
        AllocMallocExclStack pl rb.sp rb metaAddr n ∗
        StackAny (rb.sp - 0xb0#64) (cap - ctMallocStackNeed) ∗ F))
    (by sep_perm) (Reaches.pure_left fun hregs => ?_)
  -- Hop 2: `alloc_slot + 0x1cc .. +0x1e0` LL/SC loop
  have hal_freed : MemWidth.W32.isAligned (metaAddr + 0x1c#64) = true := by
    have h8 : metaAddr.toNat % 8 = 0 := hva.2.2.2.2.2.1
    unfold MemWidth.isAligned
    simp only [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    have hmod : (metaAddr + 0x1c#64).toNat % 4 = 0 := by
      rw [BitVec.toNat_add, show (0x1c#64 : BitVec 64).toNat = 28 from rfl]
      omega
    rw [BitVec.toNat_and, show (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hmod]
    rfl
  have hdup_as : mallocngCtRawCtx pl ⊢
      CodeAtomLoaded alloc_slotAtom pl ∗ mallocngCtRawCtx pl := by
    have hdup := Entails.of_eq (pers_dup (mallocngCtRawCtx pl))
    have has : mallocngCtRawCtx pl ⊢ CodeAtomLoaded alloc_slotAtom pl := by
      unfold mallocngCtRawCtx; sep_frame
    exact Entails.trans hdup (sepConj_mono_left _ has)
  have hexcl := (allocSlot_exclLoop_reaches (onExit := onExit) (pl := pl)
    (metaFreedAddr := metaAddr + 0x1c#64) (rb := rbExcl)
    hregs.2.1 hregs.2.2.2.1 hregs.2.2.2.2.1 hal_freed).frame
    (mallocngCtRawCtx pl ∗
      allocEnvWithoutFreedMask pl arenaBase metaAddr group sc off dq ∗
      AllocMallocExclStack pl rb.sp rb metaAddr n ∗
      StackAny (rb.sp - 0xb0#64) (cap - ctMallocStackNeed) ∗ F)
  have hexcl' : Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x1cc#64)
      (mallocngCtRawCtx pl ∗ regsOwn rbExcl ∗
        allocEnvOwn pl arenaBase metaAddr group sc off dq ∗
        AllocMallocExclStack pl rb.sp rb metaAddr n ∗
        StackAny (rb.sp - 0xb0#64) (cap - ctMallocStackNeed) ∗ F)
      (fun pc' =>
        ⌜pc' = pl.atomAddr alloc_slotAtom.id + 0x1e0#64⌝ ∗
        mallocngCtRawCtx pl ∗
        regsOwn { rbExcl with x6 := 0#64, pstate := subPState 6#32 6#32 } ∗
        allocEnvWithoutFreedMask pl arenaBase metaAddr group sc off dq ∗
        ptsToU32 (metaAddr + 0x1c#64) .full 4#32 ∗
        AllocMallocExclStack pl rb.sp rb metaAddr n ∗
        StackAny (rb.sp - 0xb0#64) (cap - ctMallocStackNeed) ∗ F) := by
    refine hexcl.conseq ?_ fun pc' => ?_
    · rw [allocEnvOwn_split_freedMask]
      unfold ptsToU32
      refine Entails.trans (sepConj_mono_left _ hdup_as) ?_
      sep_perm
    · unfold ptsToU32
      refine Entails.trans (by sep_perm :
          ((⌜pc' = pl.atomAddr alloc_slotAtom.id + 0x1e0#64⌝ ∗
              CodeAtomLoaded alloc_slotAtom pl ∗
              regsOwn { rbExcl with x6 := 0#64, pstate := subPState 6#32 6#32 } ∗
              ptsTo (metaAddr + 0x1c#64) .full (leBytes32 4#32)) ∗
            (mallocngCtRawCtx pl ∗
              allocEnvWithoutFreedMask pl arenaBase metaAddr group sc off dq ∗
              AllocMallocExclStack pl rb.sp rb metaAddr n ∗
              StackAny (rb.sp - 0xb0#64) (cap - ctMallocStackNeed) ∗ F)) ⊢
          (CodeAtomLoaded alloc_slotAtom pl ∗
            (⌜pc' = pl.atomAddr alloc_slotAtom.id + 0x1e0#64⌝ ∗
              mallocngCtRawCtx pl ∗
              regsOwn { rbExcl with x6 := 0#64, pstate := subPState 6#32 6#32 } ∗
              allocEnvWithoutFreedMask pl arenaBase metaAddr group sc off dq ∗
              ptsTo (metaAddr + 0x1c#64) .full (leBytes32 4#32) ∗
              AllocMallocExclStack pl rb.sp rb metaAddr n ∗
              StackAny (rb.sp - 0xb0#64) (cap - ctMallocStackNeed) ∗ F)))
        (sepConj_elim_right _ _)
  refine hexcl'.bind fun pc2 => Reaches.pure_left fun hpc2 => ?_
  subst hpc2
  -- Hop 3: `alloc_slot + 0x1e0` -> `__unlock` -> `enframe` -> `ret`
  exact malloc_postExcl_erased_ok (onExit := onExit) (F := F)
    (pl := pl) (arenaBase := arenaBase) (metaAddr := metaAddr) (group := group)
    (n := n) (cap := cap) (off := off) (dq := dq) (rb0 := rb)
    (rbPost := { rbExcl with x6 := 0#64, pstate := subPState 6#32 6#32 })
    hpl hlo hhi hn8 hsp hcap hcap_sp hregs

end VerifiedLibraries.Mallocng.Proofs.Ct
