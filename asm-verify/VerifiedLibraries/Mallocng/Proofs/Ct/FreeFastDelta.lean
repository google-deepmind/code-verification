/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Ct.FreeNull

/-!
# Deterministic CT Trace Deltas for Fast-Path `free` (`VerifiedLibraries.Mallocng.Proofs.Ct.FreeFastDelta`)

Placement-generic deterministic CT effect trace deltas and soundness certificates (`noSvcEffects`
and `ctTrace?`) for fast-path non-null `__libc_free` and `free` (`need_locks == 0`, zero `stxr`,
zero syscalls, zero `__unlock`, zero `nontrivial_free`):
- `libcFreeFastStage1CtDelta`: `+0x000 .. +0x100` (alignment check, stack prologue, header/group/meta
  validation, `meta_area.check == ctx.secret` via `.ldst64Lo12`);
- `libcFreeFastStage2CtDelta`: `+0x100 .. +0x1bc` (size-class & offset bounds, `maplen == 0` ->
  `+0x310 .. +0x348`, conditional trailing-slack footer validation when `rem > 4`);
- `libcFreeFastStage3CtDelta`: `+0x1bc .. +0x28c` (canary checks, vacate header `[p - 3] = 0xff`,
  `[p - 2..p) = 0`, non-atomic `meta.freed_mask = 6` under `need_locks == 0`, epilogue `ret`);
- `libcFreeFastCtDelta` and `freeFastCtDelta`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Proofs.Ct

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Effects
open VerifiedLibraries.Mallocng

/-! ## 1. Fast-Path `__libc_free` & `free` Deterministic CT Trace Deltas -/

/-- Stage 1 CT trace delta of `__libc_free` (`+0x000 .. +0x0fc` landing at `+0x100`). -/
@[expose] public def libcFreeFastStage1CtDelta (pl : LinkPlacement)
    (arenaBase metaAddr group : BitVec 64) (n : Nat) (off : BitVec 8) (sp : BitVec 64) :
    List Effect :=
  let lf := pl.atomAddr libc_freeAtom.id
  let ctx := pl.atomAddr malloc_contextAtom.id
  let rawPtr := allocRawPtr group n off
  let spFree := sp - 0x30#64
  [.pc lf, .branch false,
   .pc (lf + 0x04#64),
   .pc (lf + 0x08#64), .branch true,
   .pc (lf + 0x18#64), .memWrite spFree 8, .memWrite (spFree + 8#64) 8,
   .pc (lf + 0x1c#64),
   .pc (lf + 0x20#64), .memWrite (spFree + 0x10#64) 8, .memWrite (spFree + 0x18#64) 8,
   .pc (lf + 0x24#64), .memWrite (spFree + 0x20#64) 8,
   .pc (lf + 0x28#64), .memRead (rawPtr - 4#64) 1,
   .pc (lf + 0x2c#64), .memRead (rawPtr - 3#64) 1,
   .pc (lf + 0x30#64), .memRead (rawPtr - 2#64) 2,
   .pc (lf + 0x34#64),
   .pc (lf + 0x38#64), .branch true] ++
  pcRangeEffects lf 0x60 4 ++
  [.pc (lf + 0x70#64), .memRead group 8,
   .pc (lf + 0x74#64), .memRead (metaAddr + 0x10#64) 8,
   .pc (lf + 0x78#64),
   .pc (lf + 0x7c#64), .branch true,
   .pc (lf + 0x8c#64), .memRead (metaAddr + 0x20#64) 1] ++
  pcRangeEffects lf 0x90 3 ++
  [.pc (lf + 0x9c#64), .branch true,
   .pc (lf + 0xac#64), .memRead (metaAddr + 0x18#64) 4,
   .pc (lf + 0xb0#64),
   .pc (lf + 0xb4#64), .branch true,
   .pc (lf + 0xc4#64), .memRead (metaAddr + 0x1c#64) 4,
   .pc (lf + 0xc8#64),
   .pc (lf + 0xcc#64), .branch true,
   .pc (lf + 0xdc#64),
   .pc (lf + 0xe0#64),
   .pc (lf + 0xe4#64), .memRead ctx 8,
   .pc (lf + 0xe8#64), .memRead arenaBase 8,
   .pc (lf + 0xec#64),
   .pc (lf + 0xf0#64), .branch true]

/-- Stage 2 CT trace delta of `__libc_free` (`+0x100 .. +0x348` / `+0x190..+0x1b8` landing at `+0x1bc`). -/
@[expose] public def libcFreeFastStage2CtDelta (pl : LinkPlacement)
    (metaAddr group : BitVec 64) (n : Nat) (off : BitVec 8) : List Effect :=
  let lf := pl.atomAddr libc_freeAtom.id
  let roSc := pl.atomAddr malloc_size_classesAtom.id
  let sc := mallocngSizeClass n
  let slotEnd := allocSlotEnd group sc
  let rem := allocRem n off
  [.pc (lf + 0x100#64), .memRead (metaAddr + 0x20#64) 2] ++
  pcRangeEffects lf 0x104 2 ++
  [.pc (lf + 0x10c#64), .branch false] ++
  pcRangeEffects lf 0x110 2 ++
  [.pc (lf + 0x118#64), .memRead (roSc + BitVec.ofNat 64 (2 * sc.val)) 2] ++
  pcRangeEffects lf 0x11c 2 ++
  [.pc (lf + 0x124#64), .branch true] ++
  pcRangeEffects lf 0x134 2 ++
  [.pc (lf + 0x13c#64), .branch true,
   .pc (lf + 0x164#64), .memRead (metaAddr + 0x20#64) 8,
   .pc (lf + 0x168#64),
   .pc (lf + 0x16c#64), .branch true] ++
  pcRangeEffects lf 0x310 2 ++
  [.pc (lf + 0x318#64), .memRead (roSc + BitVec.ofNat 64 (2 * sc.val)) 2] ++
  pcRangeEffects lf 0x31c 9 ++
  (if rem = 4 then
     [.pc (lf + 0x340#64), .branch true]
   else
     [.pc (lf + 0x340#64), .branch false,
      .pc (lf + 0x344#64),
      .pc (lf + 0x348#64), .branch true,
      .pc (lf + 0x190#64), .memRead (slotEnd - 4#64) 4,
      .pc (lf + 0x194#64),
      .pc (lf + 0x198#64), .branch true,
      .pc (lf + 0x1a8#64), .memRead (slotEnd - 5#64) 1,
      .pc (lf + 0x1ac#64), .branch true])

/-- Stage 3 CT trace delta of `__libc_free` (`+0x1bc .. +0x28c` landing at `ret`). -/
@[expose] public def libcFreeFastStage3CtDelta (pl : LinkPlacement)
    (metaAddr group : BitVec 64) (n : Nat) (off : BitVec 8) (sp : BitVec 64) : List Effect :=
  let lf := pl.atomAddr libc_freeAtom.id
  let libc := pl.symAddr "__libc"
  let sc := mallocngSizeClass n
  let rawPtr := allocRawPtr group n off
  let slotEnd := allocSlotEnd group sc
  let spFree := sp - 0x30#64
  pcRangeEffects lf 0x1bc 2 ++
  [.pc (lf + 0x1c4#64), .branch true,
   .pc (lf + 0x1d4#64),
   .pc (lf + 0x1d8#64), .memRead (rawPtr + BitVec.ofNat 64 n) 1,
   .pc (lf + 0x1dc#64), .branch true,
   .pc (lf + 0x1ec#64), .memRead slotEnd 1,
   .pc (lf + 0x1f0#64), .branch true] ++
  pcRangeEffects lf 0x200 8 ++
  [.pc (lf + 0x220#64), .memWrite (rawPtr - 3#64) 1,
   .pc (lf + 0x224#64), .memWrite (rawPtr - 2#64) 2,
   .pc (lf + 0x228#64), .memRead (metaAddr + 0x1c#64) 4,
   .pc (lf + 0x22c#64), .memRead (metaAddr + 0x18#64) 4] ++
  pcRangeEffects lf 0x230 2 ++
  [.pc (lf + 0x238#64), .branch true,
   .pc (lf + 0x248#64), .branch false] ++
  pcRangeEffects lf 0x24c 2 ++
  [.pc (lf + 0x254#64), .branch false,
   .pc (lf + 0x258#64), .memRead (libc + 3#64) 1] ++
  pcRangeEffects lf 0x25c 2 ++
  [.pc (lf + 0x264#64), .branch true,
   .pc (lf + 0x290#64), .memWrite (metaAddr + 0x1c#64) 4,
   .pc (lf + 0x294#64),
   .pc (lf + 0x280#64), .memRead (spFree + 0x10#64) 8, .memRead (spFree + 0x18#64) 8,
   .pc (lf + 0x284#64), .memRead (spFree + 0x20#64) 8,
   .pc (lf + 0x288#64), .memRead spFree 8, .memRead (spFree + 8#64) 8,
   .pc (lf + 0x28c#64)]

/-- Combined deterministic CT trace delta for fast-path `__libc_free`. -/
@[expose] public def libcFreeFastCtDelta (pl : LinkPlacement)
    (arenaBase metaAddr group : BitVec 64) (n : Nat) (off : BitVec 8) (sp : BitVec 64) :
    List Effect :=
  libcFreeFastStage1CtDelta pl arenaBase metaAddr group n off sp ++
  libcFreeFastStage2CtDelta pl metaAddr group n off ++
  libcFreeFastStage3CtDelta pl metaAddr group n off sp

/-- Combined deterministic CT trace delta for fast-path `free` (`free -> __libc_free`). -/
@[expose] public def freeFastCtDelta (pl : LinkPlacement)
    (arenaBase metaAddr group : BitVec 64) (n : Nat) (off : BitVec 8) (sp : BitVec 64) :
    List Effect :=
  .pc (pl.atomAddr freeAtom.id) :: libcFreeFastCtDelta pl arenaBase metaAddr group n off sp

/-! ## 2. Soundness Certificates (`noSvcEffects`, `ctTrace?`) -/

private theorem ctTrace?_lit_cons_ff {e : Effect} {rest : List Effect}
    (he : ctEffect? e = some e) (hr : ctTrace? rest = some rest) :
    ctTrace? (e :: rest) = some (e :: rest) := by
  simp only [ctTrace?, List.mapM_cons, he, Option.bind_eq_bind, Option.bind_some]
  simp only [ctTrace?] at hr
  rw [hr]; rfl

private theorem noSvcEffects_nil_ff : noSvcEffects [] := fun _ h => nomatch h

private theorem noSvcEffects_cons_pc_ff (p : BitVec 64) {es : List Effect}
    (hes : noSvcEffects es) : noSvcEffects (.pc p :: es) := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hmem
  · trivial
  · exact hes x hmem

private theorem noSvcEffects_cons_br_ff (b : Bool) {es : List Effect}
    (hes : noSvcEffects es) : noSvcEffects (.branch b :: es) := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hmem
  · trivial
  · exact hes x hmem

private theorem noSvcEffects_cons_mr_ff (a : BitVec 64) (w : Nat) {es : List Effect}
    (hes : noSvcEffects es) : noSvcEffects (.memRead a w :: es) := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hmem
  · trivial
  · exact hes x hmem

private theorem noSvcEffects_cons_mw_ff (a : BitVec 64) (w : Nat) {es : List Effect}
    (hes : noSvcEffects es) : noSvcEffects (.memWrite a w :: es) := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hmem
  · trivial
  · exact hes x hmem

private theorem ctTrace?_nil_ff : ctTrace? ([] : List Effect) = some [] := rfl

private theorem ctTrace?_cons_pc_ff (p : BitVec 64) {es : List Effect}
    (h : ctTrace? es = some es) : ctTrace? (.pc p :: es) = some (.pc p :: es) :=
  ctTrace?_lit_cons_ff rfl h

private theorem ctTrace?_cons_br_ff (b : Bool) {es : List Effect}
    (h : ctTrace? es = some es) : ctTrace? (.branch b :: es) = some (.branch b :: es) :=
  ctTrace?_lit_cons_ff rfl h

private theorem ctTrace?_cons_mr_ff (a : BitVec 64) (w : Nat) {es : List Effect}
    (h : ctTrace? es = some es) : ctTrace? (.memRead a w :: es) = some (.memRead a w :: es) :=
  ctTrace?_lit_cons_ff rfl h

private theorem ctTrace?_cons_mw_ff (a : BitVec 64) (w : Nat) {es : List Effect}
    (h : ctTrace? es = some es) : ctTrace? (.memWrite a w :: es) = some (.memWrite a w :: es) :=
  ctTrace?_lit_cons_ff rfl h

macro "solve_noSvc_ff" : tactic =>
  `(tactic| repeat first
    | refine noSvcEffects_append ?_ ?_
    | refine noSvcEffects_cons_pc_ff _ ?_
    | refine noSvcEffects_cons_br_ff _ ?_
    | refine noSvcEffects_cons_mr_ff _ _ ?_
    | refine noSvcEffects_cons_mw_ff _ _ ?_
    | exact noSvcEffects_nil_ff
    | split
    | exact noSvcEffects_pcRange _ _ _)

macro "solve_ctTrace_ff" : tactic =>
  `(tactic| repeat first
    | refine ctTrace?_append_eq ?_ ?_
    | refine ctTrace?_cons_pc_ff _ ?_
    | refine ctTrace?_cons_br_ff _ ?_
    | refine ctTrace?_cons_mr_ff _ _ ?_
    | refine ctTrace?_cons_mw_ff _ _ ?_
    | exact ctTrace?_nil_ff
    | split
    | exact ctTrace?_pcRange _ _ _)

public theorem libcFreeFastStage1CtDelta_noSvc (pl : LinkPlacement)
    (arenaBase metaAddr group : BitVec 64) (n : Nat) (off : BitVec 8) (sp : BitVec 64) :
    noSvcEffects (libcFreeFastStage1CtDelta pl arenaBase metaAddr group n off sp) := by
  unfold libcFreeFastStage1CtDelta; dsimp only; solve_noSvc_ff

public theorem libcFreeFastStage1CtDelta_ctTrace? (pl : LinkPlacement)
    (arenaBase metaAddr group : BitVec 64) (n : Nat) (off : BitVec 8) (sp : BitVec 64) :
    ctTrace? (libcFreeFastStage1CtDelta pl arenaBase metaAddr group n off sp) =
      some (libcFreeFastStage1CtDelta pl arenaBase metaAddr group n off sp) := by
  unfold libcFreeFastStage1CtDelta; dsimp only; solve_ctTrace_ff

public theorem libcFreeFastStage2CtDelta_noSvc (pl : LinkPlacement)
    (metaAddr group : BitVec 64) (n : Nat) (off : BitVec 8) :
    noSvcEffects (libcFreeFastStage2CtDelta pl metaAddr group n off) := by
  unfold libcFreeFastStage2CtDelta; dsimp only; solve_noSvc_ff

public theorem libcFreeFastStage2CtDelta_ctTrace? (pl : LinkPlacement)
    (metaAddr group : BitVec 64) (n : Nat) (off : BitVec 8) :
    ctTrace? (libcFreeFastStage2CtDelta pl metaAddr group n off) =
      some (libcFreeFastStage2CtDelta pl metaAddr group n off) := by
  unfold libcFreeFastStage2CtDelta; dsimp only; solve_ctTrace_ff

public theorem libcFreeFastStage3CtDelta_noSvc (pl : LinkPlacement)
    (metaAddr group : BitVec 64) (n : Nat) (off : BitVec 8) (sp : BitVec 64) :
    noSvcEffects (libcFreeFastStage3CtDelta pl metaAddr group n off sp) := by
  unfold libcFreeFastStage3CtDelta; dsimp only; solve_noSvc_ff

public theorem libcFreeFastStage3CtDelta_ctTrace? (pl : LinkPlacement)
    (metaAddr group : BitVec 64) (n : Nat) (off : BitVec 8) (sp : BitVec 64) :
    ctTrace? (libcFreeFastStage3CtDelta pl metaAddr group n off sp) =
      some (libcFreeFastStage3CtDelta pl metaAddr group n off sp) := by
  unfold libcFreeFastStage3CtDelta; dsimp only; solve_ctTrace_ff

public theorem libcFreeFastCtDelta_noSvc (pl : LinkPlacement)
    (arenaBase metaAddr group : BitVec 64) (n : Nat) (off : BitVec 8) (sp : BitVec 64) :
    noSvcEffects (libcFreeFastCtDelta pl arenaBase metaAddr group n off sp) := by
  unfold libcFreeFastCtDelta
  exact noSvcEffects_append
    (noSvcEffects_append
      (libcFreeFastStage1CtDelta_noSvc pl arenaBase metaAddr group n off sp)
      (libcFreeFastStage2CtDelta_noSvc pl metaAddr group n off))
    (libcFreeFastStage3CtDelta_noSvc pl metaAddr group n off sp)

public theorem libcFreeFastCtDelta_ctTrace? (pl : LinkPlacement)
    (arenaBase metaAddr group : BitVec 64) (n : Nat) (off : BitVec 8) (sp : BitVec 64) :
    ctTrace? (libcFreeFastCtDelta pl arenaBase metaAddr group n off sp) =
      some (libcFreeFastCtDelta pl arenaBase metaAddr group n off sp) := by
  unfold libcFreeFastCtDelta
  exact ctTrace?_append_eq
    (ctTrace?_append_eq
      (libcFreeFastStage1CtDelta_ctTrace? pl arenaBase metaAddr group n off sp)
      (libcFreeFastStage2CtDelta_ctTrace? pl metaAddr group n off))
    (libcFreeFastStage3CtDelta_ctTrace? pl metaAddr group n off sp)

public theorem freeFastCtDelta_noSvc (pl : LinkPlacement)
    (arenaBase metaAddr group : BitVec 64) (n : Nat) (off : BitVec 8) (sp : BitVec 64) :
    noSvcEffects (freeFastCtDelta pl arenaBase metaAddr group n off sp) := by
  unfold freeFastCtDelta
  exact noSvcEffects_cons_pc_ff _
    (libcFreeFastCtDelta_noSvc pl arenaBase metaAddr group n off sp)

public theorem freeFastCtDelta_ctTrace? (pl : LinkPlacement)
    (arenaBase metaAddr group : BitVec 64) (n : Nat) (off : BitVec 8) (sp : BitVec 64) :
    ctTrace? (freeFastCtDelta pl arenaBase metaAddr group n off sp) =
      some (freeFastCtDelta pl arenaBase metaAddr group n off sp) := by
  unfold freeFastCtDelta
  exact ctTrace?_cons_pc_ff _
    (libcFreeFastCtDelta_ctTrace? pl arenaBase metaAddr group n off sp)

end VerifiedLibraries.Mallocng.Proofs.Ct
