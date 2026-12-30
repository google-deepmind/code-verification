/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Ct.Step

import ProofLib.Arm64.Sep.Tactics

/-!
# Constant-Time `free(NULL)` & Fast-Path `__unlock` (`VerifiedLibraries.Mallocng.Proofs.Ct.FreeNull`)

Placement-generic strict-`FEAT_DIT` (`ReachesEffAt` / `ctTraceOwn`) and Track-2 erased
(`effErased` / `Reaches`) contracts, deterministic CT trace deltas, and PC-bound/alignment
certificates for:
1. `__libc_free(NULL)` (2 instructions: `+0x000 cbz x0, +0x358` -> `+0x358 ret`, zero memory
   accesses, zero stack);
2. `free(NULL)` (3 instructions: `free +0x000 b __libc_free` -> `__libc_free(NULL)`, zero memory
   accesses, zero stack);
3. `__unlock(lock)` fast path when `*lock = 0#32` (4 instructions: `+0x000 mov x3, x0` ->
   `+0x004 ldr w0, [x0]` -> `+0x008 tbnz w0, #0x1f, +0x10` [not taken] -> `+0x00c ret`, zero
   relocations, zero stack).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Proofs.Ct

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Effects AtomSep.ABI.V2
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

/-! ## 1. Deterministic Public CT Trace Deltas & Soundness Certificates -/

/-- Deterministic CT trace delta for `__libc_free(NULL)` (`+0x000 cbz x0, +0x358` -> `+0x358 ret`). -/
@[expose] public def libcFreeNullCtDelta (pl : LinkPlacement) : List Effect :=
  let lf := pl.atomAddr libc_freeAtom.id
  [.pc lf, .branch true, .pc (lf + 0x358#64)]

/-- Deterministic CT trace delta for `free(NULL)` (`free -> __libc_free(NULL)`). -/
@[expose] public def freeNullCtDelta (pl : LinkPlacement) : List Effect :=
  .pc (pl.atomAddr freeAtom.id) :: libcFreeNullCtDelta pl

/-- Deterministic CT trace delta for fast-path `__unlock(lockAddr)` when `*lockAddr = 0#32`. -/
@[expose] public def unlockFastCtDelta (pl : LinkPlacement) (lockAddr : BitVec 64) : List Effect :=
  let u := pl.atomAddr unlockAtom.id
  [.pc u,
   .pc (u + 4#64), .memRead lockAddr 4,
   .pc (u + 8#64), .branch false,
   .pc (u + 12#64)]

public theorem libcFreeNullCtDelta_noSvc (pl : LinkPlacement) :
    noSvcEffects (libcFreeNullCtDelta pl) := by
  intro e he
  simp only [libcFreeNullCtDelta, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> trivial

public theorem libcFreeNullCtDelta_ctTrace? (pl : LinkPlacement) :
    ctTrace? (libcFreeNullCtDelta pl) = some (libcFreeNullCtDelta pl) := rfl

public theorem libcFreeNullCtDelta_pcs_in_atoms (pl : LinkPlacement) :
    TracePcsInAtoms pl [libc_freeAtom] (libcFreeNullCtDelta pl) := by
  intro pc hmem
  simp only [libcFreeNullCtDelta, List.mem_cons, List.not_mem_nil, or_false, false_or,
    AsmCore.Effect.pc.injEq, reduceCtorEq] at hmem
  rcases hmem with rfl | rfl
  · exact ⟨libc_freeAtom, List.mem_cons_self, 0, by decide, by decide +kernel, by simp⟩
  · exact ⟨libc_freeAtom, List.mem_cons_self, 0x358, by decide, by decide +kernel, rfl⟩

public theorem freeNullCtDelta_noSvc (pl : LinkPlacement) :
    noSvcEffects (freeNullCtDelta pl) := by
  intro e he
  simp only [freeNullCtDelta, libcFreeNullCtDelta, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> trivial

public theorem freeNullCtDelta_ctTrace? (pl : LinkPlacement) :
    ctTrace? (freeNullCtDelta pl) = some (freeNullCtDelta pl) := rfl

public theorem freeNullCtDelta_pcs_in_atoms (pl : LinkPlacement) :
    TracePcsInAtoms pl [freeAtom, libc_freeAtom] (freeNullCtDelta pl) := by
  intro pc hmem
  simp only [freeNullCtDelta, libcFreeNullCtDelta, List.mem_cons, List.not_mem_nil, or_false,
    false_or, AsmCore.Effect.pc.injEq, reduceCtorEq] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact ⟨freeAtom, by simp, 0, by decide, by decide, by simp⟩
  · exact ⟨libc_freeAtom, by simp, 0, by decide, by decide +kernel, by simp⟩
  · exact ⟨libc_freeAtom, by simp, 0x358, by decide, by decide +kernel, rfl⟩

public theorem freeNullCtDelta_pc_aligned {pl : LinkPlacement}
    (hf : (pl.atomAddr freeAtom.id).toNat % 4 = 0)
    (hlf : (pl.atomAddr libc_freeAtom.id).toNat % 4 = 0) :
    ∀ pc, Effect.pc pc ∈ freeNullCtDelta pl → pc.toNat % 4 = 0 :=
  tracePcs_aligned_of_inAtoms (fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption) (freeNullCtDelta_pcs_in_atoms pl)

public theorem unlockFastCtDelta_noSvc (pl : LinkPlacement) (lockAddr : BitVec 64) :
    noSvcEffects (unlockFastCtDelta pl lockAddr) := by
  intro e he
  simp only [unlockFastCtDelta, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

public theorem unlockFastCtDelta_ctTrace? (pl : LinkPlacement) (lockAddr : BitVec 64) :
    ctTrace? (unlockFastCtDelta pl lockAddr) = some (unlockFastCtDelta pl lockAddr) := rfl

public theorem unlockFastCtDelta_pcs_in_atoms (pl : LinkPlacement) (lockAddr : BitVec 64) :
    TracePcsInAtoms pl [unlockAtom] (unlockFastCtDelta pl lockAddr) := by
  intro pc hmem
  simp only [unlockFastCtDelta, List.mem_cons, List.not_mem_nil, or_false, false_or,
    AsmCore.Effect.pc.injEq, reduceCtorEq] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact ⟨unlockAtom, by simp, 0, by decide, by decide, by simp⟩
  · exact ⟨unlockAtom, by simp, 4, by decide, by decide, rfl⟩
  · exact ⟨unlockAtom, by simp, 8, by decide, by decide, rfl⟩
  · exact ⟨unlockAtom, by simp, 12, by decide, by decide, rfl⟩

/-! ## 2. `__libc_free(NULL)` & `free(NULL)` Mode-Polymorphic & CT Contracts -/

/-- Mode-polymorphic `__libc_free(NULL)` proof over any `ctx` providing `CodeAtomLoaded libc_freeAtom pl`
    and `allocModeCtx m`. -/
public theorem libcFreeNull_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hx0 : rb.x0 = 0#64) :
    ReachesEffAt onExit (pl.atomAddr libc_freeAtom.id)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ F)
      rb.x30
      (ctx ∗ allocTrace m (ct0 ++ libcFreeNullCtDelta pl) ∗ regsOwn rb ∗ F) := by
  have hpc0 : pl.atomAddr libc_freeAtom.id = pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0 := by
    simp
  rw [hpc0]
  refine cps_atom_condBr (atom := libc_freeAtom) (off := 0) (taken := true)
    (inst := .cbz .W64 false .x0 0x358#64) (rb' := rb)
    (nextPc := pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x358)
    hcode hmode (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel)
    (by
      have hpc' : (pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0) + 0x358#64 =
          pl.atomAddr libc_freeAtom.id + BitVec.ofNat 64 0x358 := by bv_omega
      simp only [evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
        hx0, BitVec.toNat_ofNat, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hpc'])
    (by
      simp only [condBrTaken?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
        hx0, BitVec.toNat_ofNat, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])
    (by decide) (by decide) ?_
  refine cps_atom_ret (atom := libc_freeAtom) (off := 0x358)
    hcode hmode (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel) ?_
  refine cps_finish_trace (ct2 := ct0 ++ libcFreeNullCtDelta pl) ?_ Entails.rfl
  simp [libcFreeNullCtDelta, List.append_assoc]

/-- Mode-polymorphic `free(NULL)` proof over `freeNullCtCodeCtx m pl` (only `freeAtom` +
    `libc_freeAtom` required, zero memory accesses, zero stack). -/
public theorem freeNull_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs} {ct0 : List Effect}
    (hpl : FreeNullCtPlacement pl)
    (hcode_f : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hx0 : rb.x0 = 0#64) :
    ReachesEffAt onExit (pl.symAddr "free")
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ F)
      rb.x30
      (ctx ∗ allocTrace m (ct0 ++ freeNullCtDelta pl) ∗ regsOwn rb ∗ F) := by
  rw [hpl.sym_free]
  have hpc0 : pl.atomAddr freeAtom.id = pl.atomAddr freeAtom.id + BitVec.ofNat 64 0 := by simp
  rw [hpc0]
  refine cps_atom_jump26 (atom := freeAtom) (off := 0)
    (r := { offset := 0, kind := .jump26, target := .sym "__libc_free" false, addend := 0 })
    (dest := pl.atomAddr libc_freeAtom.id)
    hcode_f hmode (by decide) (by decide) (by decide) rfl hpl.ven_free
    (by simp [LinkPlacement.targetBase, hpl.sym_libc_free])
    (by decide) (by decide) (by decide) ?_
  have hlf := libcFreeNull_m_ok (m := m) (onExit := onExit) (ctx := ctx) (F := F)
    (pl := pl) (rb := rb) (ct0 := ct0 ++ [.pc (pl.atomAddr freeAtom.id + BitVec.ofNat 64 0)])
    hcode_lf hmode hx0
  refine hlf.conseq Entails.rfl ?_
  have htr : (ct0 ++ [.pc (pl.atomAddr freeAtom.id + BitVec.ofNat 64 0)]) ++ libcFreeNullCtDelta pl =
      ct0 ++ freeNullCtDelta pl := by
    simp [freeNullCtDelta, List.append_assoc]
  rw [htr]
  exact Entails.rfl

/-- Strict-`FEAT_DIT` constant-time `free(NULL)` contract over `freeNullCtCodeCtx .ct pl`. -/
public theorem freeNull_reachesEff_ct
    {onExit : ProcessOutcome → List Effect → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {ct0 : List Effect}
    (hpl : FreeNullCtPlacement pl)
    (hx0 : rb.x0 = 0#64) :
    ReachesEffAt onExit (pl.symAddr "free")
      (freeNullCtCodeCtx .ct pl ∗ ctTraceOwn ct0 ∗ regsOwn rb)
      rb.x30
      (freeNullCtCodeCtx .ct pl ∗ ctTraceOwn (ct0 ++ freeNullCtDelta pl) ∗ regsOwn rb) := by
  have h := freeNull_m_ok (m := .ct) (onExit := onExit)
    (ctx := freeNullCtCodeCtx .ct pl) (F := emp) (pl := pl) (rb := rb) (ct0 := ct0) hpl
    (by unfold freeNullCtCodeCtx freeNullCtRawCtx; sep_frame)
    (by unfold freeNullCtCodeCtx freeNullCtRawCtx; sep_frame)
    (by unfold freeNullCtCodeCtx; sep_frame) hx0
  exact h.conseq (by dsimp only [allocTrace]; sep_perm) (by dsimp only [allocTrace]; sep_perm)

/-- Strict-`FEAT_DIT` constant-time `__libc_free(NULL)` contract over `freeNullCtCodeCtx .ct pl`. -/
public theorem libcFreeNull_reachesEff_ct
    {onExit : ProcessOutcome → List Effect → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {ct0 : List Effect}
    (hpl : FreeNullCtPlacement pl)
    (hx0 : rb.x0 = 0#64) :
    ReachesEffAt onExit (pl.symAddr "__libc_free")
      (freeNullCtCodeCtx .ct pl ∗ ctTraceOwn ct0 ∗ regsOwn rb)
      rb.x30
      (freeNullCtCodeCtx .ct pl ∗ ctTraceOwn (ct0 ++ libcFreeNullCtDelta pl) ∗ regsOwn rb) := by
  rw [hpl.sym_libc_free]
  have h := libcFreeNull_m_ok (m := .ct) (onExit := onExit)
    (ctx := freeNullCtCodeCtx .ct pl) (F := emp) (pl := pl) (rb := rb) (ct0 := ct0)
    (by unfold freeNullCtCodeCtx freeNullCtRawCtx; sep_frame)
    (by unfold freeNullCtCodeCtx; sep_frame) hx0
  exact h.conseq (by dsimp only [allocTrace]; sep_perm) (by dsimp only [allocTrace]; sep_perm)

/-- Track-2 erased `Reaches` contract for `free(NULL)` over `freeNullCtRawCtx pl`. -/
public theorem freeNull_erased_ok
    {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs}
    (hpl : FreeNullCtPlacement pl)
    (hx0 : rb.x0 = 0#64) :
    Reaches onExit (pl.symAddr "free")
      (freeNullCtRawCtx pl ∗ regsOwn rb)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ freeNullCtRawCtx pl ∗ regsOwn rb) := by
  have h := freeNull_m_ok (m := .erased) (onExit := fun out _ => onExit out)
    (ctx := freeNullCtCodeCtx .erased pl) (F := emp) (pl := pl) (rb := rb) (ct0 := []) hpl
    (by unfold freeNullCtCodeCtx freeNullCtRawCtx; sep_frame)
    (by unfold freeNullCtCodeCtx freeNullCtRawCtx; sep_frame)
    (by unfold freeNullCtCodeCtx; sep_frame) hx0
  refine reaches_of_reachesEffAt_erased ?_
  refine h.conseq ?_ ?_
  · dsimp only [freeNullCtCodeCtx, allocModeCtx, allocTrace]; sep_perm
  · dsimp only [freeNullCtCodeCtx, allocModeCtx, allocTrace]
    refine Entails.trans (by sep_perm :
        ((freeNullCtRawCtx pl ∗ effErased) ∗ emp ∗ regsOwn rb ∗ emp) ⊢
        (effErased ∗ (freeNullCtRawCtx pl ∗ regsOwn rb))) (sepConj_elim_right _ _)

/-! ## 3. Fast-Path `__unlock` (`*lock == 0`) Mode-Polymorphic & CT Contracts -/

/-- Mode-polymorphic fast-path `__unlock(lockAddr)` (`*lockAddr = 0#32`, 4 instructions, zero
    relocations, zero stack) over `CodeAtomLoaded unlockAtom pl`. -/
public theorem unlockFast_m_ok {m : AllocEffMode}
    {onExit : ProcessOutcome → List Effect → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {lockAddr : BitVec 64} {dq : Dfrac}
    {rb : MachineRegs} {ct0 : List Effect}
    (hcode : ctx ⊢ CodeAtomLoaded unlockAtom pl)
    (hmode : ctx ⊢ allocModeCtx m)
    (hx0 : rb.x0 = lockAddr) :
    let rbOut : MachineRegs := { rb with x0 := 0#64, x3 := lockAddr }
    ReachesEffAt onExit (pl.atomAddr unlockAtom.id)
      (ctx ∗ allocTrace m ct0 ∗ regsOwn rb ∗ ptsToU32 lockAddr dq 0#32 ∗ F)
      rb.x30
      (ctx ∗ allocTrace m (ct0 ++ unlockFastCtDelta pl lockAddr) ∗
        regsOwn rbOut ∗ ptsToU32 lockAddr dq 0#32 ∗ F) := by
  intro rbOut
  have hpc0 : pl.atomAddr unlockAtom.id = pl.atomAddr unlockAtom.id + BitVec.ofNat 64 0 := by simp
  rw [hpc0]
  -- +0x000: mov x3, x0
  refine cps_atom_pure (atom := unlockAtom) (off := 0)
    (inst := .logicalShift .W64 .ORR .x3 .xzr .x0 .LSL 0)
    (nextPc := pl.atomAddr unlockAtom.id + BitVec.ofNat 64 4)
    (rb' := { rb with x3 := lockAddr })
    hcode hmode (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      have hpc4 : (pl.atomAddr unlockAtom.id + BitVec.ofNat 64 0) + 4#64 =
          pl.atomAddr unlockAtom.id + BitVec.ofNat 64 4 := by bv_omega
      have hx0' : rb.readReg .W64 .x0 = lockAddr := hx0
      have hxzr : rb.readReg .W64 .xzr = 0#64 := rfl
      have hsh : shift64 lockAddr .LSL 0 = lockAddr := by simp [shift64]
      dsimp only [evalPureInstr?, evalLogicalShiftPure, evalLogicalPure, shiftVal, applyOptPState]
      rw [hx0', hxzr, hpc4, hsh, BitVec.zero_or]
      rfl)
    (by decide) (by decide) (by decide) ?_
  -- +0x004: ldr w0, [x0]
  unfold ptsToU32
  refine cps_atom_read (atom := unlockAtom) (off := 4)
    (inst := .ldr .W32 .W32 false .x0 (.Offset .x0 0#64))
    (ea := lockAddr) (width := 4)
    (nextPc := pl.atomAddr unlockAtom.id + BitVec.ofNat 64 8)
    (rb' := rbOut) (effs := [.memRead lockAddr 4])
    hcode hmode (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl
    (by simp [evalMemReadAddr?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx0])
    (by decide)
    (by
      have hpc8 : (pl.atomAddr unlockAtom.id + BitVec.ofNat 64 4) + 4#64 =
          pl.atomAddr unlockAtom.id + BitVec.ofNat 64 8 := by bv_omega
      dsimp only [evalMemReadFinish?, evalAddrModePure]
      rw [hpc8]; rfl)
    (by simp [evalMemReadEff?, evalAddrModePure, MachineRegs.readReg64, MachineRegs.readGpr, hx0])
    (by decide) ?_
  -- +0x008: tbnz w0, #0x1f, +0x8 (not taken since w0 = 0)
  refine cps_atom_condBr (atom := unlockAtom) (off := 8) (taken := false)
    (inst := .tbz .W32 true .x0 31 8#64)
    (nextPc := pl.atomAddr unlockAtom.id + BitVec.ofNat 64 12)
    (rb' := rbOut)
    hcode hmode (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      have hpc12 : (pl.atomAddr unlockAtom.id + BitVec.ofNat 64 8) + 4#64 =
          pl.atomAddr unlockAtom.id + BitVec.ofNat 64 12 := by bv_omega
      have hx0' : rbOut.readReg64 .x0 = 0#64 := rfl
      simp only [evalPureInstr?, hpc12, hx0']; rfl)
    (by
      have hx0' : rbOut.readReg64 .x0 = 0#64 := rfl
      simp only [condBrTaken?, hx0']; rfl)
    (by decide) (by decide) ?_
  -- +0x00c: ret
  refine cps_atom_ret (atom := unlockAtom) (off := 12)
    hcode hmode (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  refine cps_finish_trace (ct2 := ct0 ++ unlockFastCtDelta pl lockAddr) ?_ Entails.rfl
  simp [unlockFastCtDelta, List.append_assoc]

/-- Strict-`FEAT_DIT` constant-time fast-path `__unlock(lockAddr)` contract. -/
public theorem unlockFast_reachesEff_ct
    {onExit : ProcessOutcome → List Effect → Prop}
    {pl : LinkPlacement} {lockAddr : BitVec 64} {dq : Dfrac}
    {rb : MachineRegs} {ct0 : List Effect}
    (hsym : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id)
    (hx0 : rb.x0 = lockAddr) :
    let rbOut : MachineRegs := { rb with x0 := 0#64, x3 := lockAddr }
    ReachesEffAt onExit (pl.symAddr "__unlock")
      ((CodeAtomLoaded unlockAtom pl ∗ allocModeCtx .ct) ∗ ctTraceOwn ct0 ∗
        regsOwn rb ∗ ptsToU32 lockAddr dq 0#32)
      rb.x30
      ((CodeAtomLoaded unlockAtom pl ∗ allocModeCtx .ct) ∗
        ctTraceOwn (ct0 ++ unlockFastCtDelta pl lockAddr) ∗
        regsOwn rbOut ∗ ptsToU32 lockAddr dq 0#32) := by
  rw [hsym]
  have h := unlockFast_m_ok (m := .ct) (onExit := onExit)
    (ctx := CodeAtomLoaded unlockAtom pl ∗ allocModeCtx .ct) (F := emp)
    (pl := pl) (lockAddr := lockAddr) (dq := dq) (rb := rb) (ct0 := ct0)
    (sepConj_elim_left _ _) (sepConj_elim_right _ _) hx0
  exact h.conseq (by dsimp only [allocTrace]; sep_perm) (by dsimp only [allocTrace]; sep_perm)

/-- Track-2 erased `Reaches` contract for fast-path `__unlock(lockAddr)`. -/
public theorem unlockFast_erased_ok
    {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {lockAddr : BitVec 64} {dq : Dfrac}
    {rb : MachineRegs}
    (hsym : pl.symAddr "__unlock" = pl.atomAddr unlockAtom.id)
    (hx0 : rb.x0 = lockAddr) :
    let rbOut : MachineRegs := { rb with x0 := 0#64, x3 := lockAddr }
    Reaches onExit (pl.symAddr "__unlock")
      (CodeAtomLoaded unlockAtom pl ∗ regsOwn rb ∗ ptsToU32 lockAddr dq 0#32)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ CodeAtomLoaded unlockAtom pl ∗
        regsOwn rbOut ∗ ptsToU32 lockAddr dq 0#32) := by
  rw [hsym]
  have h := unlockFast_m_ok (m := .erased) (onExit := fun out _ => onExit out)
    (ctx := CodeAtomLoaded unlockAtom pl ∗ allocModeCtx .erased) (F := emp)
    (pl := pl) (lockAddr := lockAddr) (dq := dq) (rb := rb) (ct0 := [])
    (sepConj_elim_left _ _) (sepConj_elim_right _ _) hx0
  refine reaches_of_reachesEffAt_erased ?_
  refine h.conseq ?_ ?_
  · dsimp only [allocModeCtx, allocTrace]; sep_perm
  · dsimp only [allocModeCtx, allocTrace]
    refine Entails.trans (by sep_perm :
        ((CodeAtomLoaded unlockAtom pl ∗ effErased) ∗ emp ∗
          regsOwn { rb with x0 := 0#64, x3 := lockAddr } ∗ ptsToU32 lockAddr dq 0#32 ∗ emp) ⊢
        (effErased ∗ (CodeAtomLoaded unlockAtom pl ∗
          regsOwn { rb with x0 := 0#64, x3 := lockAddr } ∗ ptsToU32 lockAddr dq 0#32)))
      (sepConj_elim_right _ _)

end VerifiedLibraries.Mallocng.Proofs.Ct
