/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.Mallocng.Proofs.AlignedAllocBase
public import VerifiedLibraries.CxxAbi.Generated.CxxAbiAtoms

import ProofLib.Arm64.ABI.DeriveFnSpecs
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.CxxAbi.Generated.OperatorNewDecomp
import VerifiedLibraries.CxxAbi.Generated.OperatorNewNothrowDecomp
import VerifiedLibraries.CxxAbi.Generated.OperatorNewArrayNothrowDecomp
import VerifiedLibraries.CxxAbi.Generated.OperatorNewAlignedDecomp
import VerifiedLibraries.CxxAbi.Generated.OperatorNewAlignedNothrowDecomp
import VerifiedLibraries.CxxAbi.Generated.OperatorNewArrayAlignedNothrowDecomp

/-!
# Itanium C++ ABI `operator new` / `operator delete` Proofs (`VerifiedLibraries.CxxAbi.Proofs.NewDelete`)

Verifies all 20 `operator new` / `operator delete` atoms in `VerifiedLibraries.CxxAbi` via
ProofLib V5 (`Generated/*Decomp.lean` + Tier 0 `MidProg` `abiCallOk_of_midFn_ext` for the 6
non-trampoline `operator new` atoms) and `ProofLib.Arm64.Core.ObjUnit.tail_atom_jump26_addend`
(for the 14 single-instruction `b` trampolines):
1. Unaligned `operator new` (4 atoms: `_Znwm`, `_Znam`, `_ZnwmRKSt9nothrow_t`, `_ZnamRKSt9nothrow_t`),
   parameterized over any non-OOM `mallocNonOomSpec` contract (`cxxNewNonOomSpec`).
2. Aligned `operator new` (4 atoms: `_ZnwmSt11align_val_t`, `_ZnamSt11align_val_t`,
   `_ZnwmSt11align_val_tRKSt9nothrow_t`, `_ZnamSt11align_val_tRKSt9nothrow_t`),
   parameterized over any non-OOM `alignedAllocNonOomSpec` contract (`cxxNewAlignedNonOomSpec`).
3. All 12 `operator delete` / `operator delete[]` overloads (single-instruction `b free`
   tail-call trampolines), lifted generically via `cxx_delete_tailcall_free_ok` over ANY
   `free` `AbiSpec` (both `freeSpec` and `freeNullSpec`, or custom allocator contracts).
-/

set_option autoImplicit false

namespace VerifiedLibraries.CxxAbi

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 VerifiedLibraries.Mallocng
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.CxxAbi.Generated.OperatorNewDecomp
open VerifiedLibraries.CxxAbi.Generated.OperatorNewNothrowDecomp
open VerifiedLibraries.CxxAbi.Generated.OperatorNewArrayNothrowDecomp
open VerifiedLibraries.CxxAbi.Generated.OperatorNewAlignedDecomp
open VerifiedLibraries.CxxAbi.Generated.OperatorNewAlignedNothrowDecomp
open VerifiedLibraries.CxxAbi.Generated.OperatorNewArrayAlignedNothrowDecomp

public section

/-! ## 1. Specifications (`cxxNewNonOomSpec`, `cxxNewAlignedNonOomSpec`) -/

/-- Non-OOM AAPCS64 `operator new(size)` / `operator new[](size)` (throwing and `nothrow`)
    contract parameterized over any `heap`/`block` allocator predicates.
    Following C++ `[basic.stc.dynamic.allocation]`, a zero-byte request (`rb.x0 = 0#64`)
    clamps to `req = max rb.x0.toNat 1 = 1` and returns a non-null 16-byte-aligned pointer. -/
@[expose] def cxxNewNonOomSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := max rb.x0.toNat 1
    ⌜req ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mallocPhysCost req ≤ physAvail ∧
      Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let req := max rb.x0.toNat 1
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)

#derive_abi_frames cxxNewNonOomSpec

/-- Non-OOM AAPCS64 aligned `operator new(size, align)` / `operator new[](size, align)`
    (throwing and `nothrow`) contract for `align ∈ {1, 2, 4, 8, 16}` (`rb.x0 = size`,
    `rb.x1 = align`), clamping zero-byte requests to `req = max rb.x0.toNat 1` and
    delegating to `aligned_alloc(align, req)`. -/
@[expose] def cxxNewAlignedNonOomSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail : Nat)
    (maxReq : Nat := Pure.MMAP_THRESHOLD - 1) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let align := rb.x1.toNat
    let req := max rb.x0.toNat 1
    ⌜(align = 1 ∨ align = 2 ∨ align = 4 ∨ align = 8 ∨ align = 16) ∧
      req ≤ maxReq ∧
      Pure.mallocPhysCost req ≤ physAvail ∧
      Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let align := rb.x1.toNat
    let req := max rb.x0.toNat 1
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat % align = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)

#derive_abi_frames cxxNewAlignedNonOomSpec

end -- public section

/-! ## 2. Private V5 Pre/Post Specs, Veneer/Clamp Lemmas, & Generic Tail-Call Helper -/

private def mallocPre (heap : Nat → Nat → SepProp) (physAvail slotsAvail : Nat) :
    List (BitVec 64) → SepProp
  | [req] =>
      ⌜1 ≤ req.toNat ∧
        req.toNat ≤ Pure.MAX_MALLOC_REQ ∧
        Pure.mallocPhysCost req.toNat ≤ physAvail ∧
        Pure.mallocSlotsCost req.toNat ≤ slotsAvail⌝ ∗
      heap physAvail slotsAvail
  | _ => ⌜False⌝

private def mallocPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [req], [ptr] =>
      ⌜ptr ≠ 0#64 ∧
        ptr.toNat % 16 = 0 ∧
        ptr.toNat + req.toNat ≤ USER_VA_LIMIT ∧
        ptr.toNat + req.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req.toNat ∗
      block ptr req.toNat ∗
      heap (physAvail - Pure.mallocPhysCost req.toNat) (slotsAvail - Pure.mallocSlotsCost req.toNat)
  | _, _ => ⌜False⌝

private def cxxNewPre (heap : Nat → Nat → SepProp) (physAvail slotsAvail : Nat) :
    List (BitVec 64) → SepProp
  | [sz] =>
      let req := max sz.toNat 1
      ⌜req ≤ Pure.MAX_MALLOC_REQ ∧
        Pure.mallocPhysCost req ≤ physAvail ∧
        Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
      heap physAvail slotsAvail
  | _ => ⌜False⌝

private def cxxNewPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [sz], [ptr] =>
      let req := max sz.toNat 1
      ⌜ptr ≠ 0#64 ∧
        ptr.toNat % 16 = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧
        ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req ∗
      block ptr req ∗
      heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)
  | _, _ => ⌜False⌝

private def alignedAllocPre (heap : Nat → Nat → SepProp) (physAvail slotsAvail maxReq : Nat) :
    List (BitVec 64) → SepProp
  | [al, req] =>
      ⌜(al.toNat = 1 ∨ al.toNat = 2 ∨ al.toNat = 4 ∨ al.toNat = 8 ∨ al.toNat = 16) ∧
        1 ≤ req.toNat ∧
        req.toNat ≤ maxReq ∧
        Pure.mallocPhysCost req.toNat ≤ physAvail ∧
        Pure.mallocSlotsCost req.toNat ≤ slotsAvail⌝ ∗
      heap physAvail slotsAvail
  | _ => ⌜False⌝

private def alignedAllocPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [al, req], [ptr] =>
      ⌜ptr ≠ 0#64 ∧
        ptr.toNat % 16 = 0 ∧
        ptr.toNat % al.toNat = 0 ∧
        ptr.toNat + req.toNat ≤ USER_VA_LIMIT ∧
        ptr.toNat + req.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req.toNat ∗
      block ptr req.toNat ∗
      heap (physAvail - Pure.mallocPhysCost req.toNat) (slotsAvail - Pure.mallocSlotsCost req.toNat)
  | _, _ => ⌜False⌝

private def cxxNewAlignedPre (heap : Nat → Nat → SepProp) (physAvail slotsAvail maxReq : Nat) :
    List (BitVec 64) → SepProp
  | [sz, al] =>
      let req := max sz.toNat 1
      ⌜(al.toNat = 1 ∨ al.toNat = 2 ∨ al.toNat = 4 ∨ al.toNat = 8 ∨ al.toNat = 16) ∧
        req ≤ maxReq ∧
        Pure.mallocPhysCost req ≤ physAvail ∧
        Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
      heap physAvail slotsAvail
  | _ => ⌜False⌝

private def cxxNewAlignedPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | [sz, al], [ptr] =>
      let req := max sz.toNat 1
      ⌜ptr ≠ 0#64 ∧
        ptr.toNat % 16 = 0 ∧
        ptr.toNat % al.toNat = 0 ∧
        ptr.toNat + req ≤ USER_VA_LIMIT ∧
        ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req ∗
      block ptr req ∗
      heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)
  | _, _ => ⌜False⌝

private theorem atomVeneersLoaded_of_single_none {ctx : SepProp}
    (atom : CodeAtom) (pl : LinkPlacement) (off : Nat)
    (hVen : pl.veneerAt atom.id off = none)
    (hAll : atom.relocs.all (fun r => decide ((r.kind = .call26 ∨ r.kind = .jump26) → r.offset = off)) = true := by decide) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (affine_elim ctx)
    (atomVeneersLoaded_of_relocs fun r hr hk => by
      have hmem := (List.all_eq_true.mp hAll) r hr
      simp only [decide_eq_true_eq] at hmem
      rw [hmem hk]; exact hVen)

private theorem atomLiveVeneersLoaded_of_single_none {ctx : SepProp}
    (atom : CodeAtom) (hints : Arm64AtomHints) (pl : LinkPlacement) (off : Nat)
    (hVen : pl.veneerAt atom.id off = none)
    (hAll : atom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      !(hints.blocks.any fun b => !b.dead && b.off ≤ r.offset && r.offset < b.off + b.insnsLen * 4) ||
      r.offset == off) = true := by decide) :
    ctx ⊢ AtomLiveVeneersLoaded atom hints pl :=
  Entails.trans (affine_elim ctx)
    (atomLiveVeneersLoaded_of_relocs fun r hr hk ⟨b, hb, hdead, hlo, hhi⟩ => by
      have hmem := (List.all_eq_true.mp hAll) r hr
      have hk' : (r.kind == .call26 || r.kind == .jump26) = true := by
        rcases hk with h | h <;> simp [h]
      have hb' : (hints.blocks.any fun b => !b.dead && b.off ≤ r.offset && r.offset < b.off + b.insnsLen * 4) = true :=
        List.any_eq_true.mpr ⟨b, hb, by simp [hdead, hlo, hhi]⟩
      simp only [hk', hb', Bool.not_true, Bool.false_or, beq_iff_eq] at hmem
      rw [hmem]; exact hVen)

private theorem clamp_ult_toNat (sz : BitVec 64) :
    (if (1#64 : BitVec 64).ult sz = true then sz else 1#64).toNat = max sz.toNat 1 := by
  by_cases h : (1#64 : BitVec 64).ult sz = true
  · simp only [h, ↓reduceIte]
    have hlt : 1 < sz.toNat := by
      simpa [BitVec.ult] using h
    omega
  · simp only [h]
    have hle : sz.toNat ≤ 1 := by
      have hnl : ¬ (1 < sz.toNat) := fun hlt => h (by simpa [BitVec.ult] using hlt)
      omega
    exact (Nat.max_eq_right hle).symm

private theorem operatorNew_cc_eq : operatorNew_cc = aapcs64CallConv 1 1 0 0 false := by decide
private theorem operatorNew_frame_eq : operatorNew_hints.frameSize = 16 := by decide
private theorem operatorNewNothrow_cc_eq : operatorNewNothrow_cc = aapcs64CallConv 1 1 0 0 false := by decide
private theorem operatorNewNothrow_frame_eq : operatorNewNothrow_hints.frameSize = 0 := by decide
private theorem operatorNewArrayNothrow_cc_eq : operatorNewArrayNothrow_cc = aapcs64CallConv 1 1 0 0 false := by decide
private theorem operatorNewArrayNothrow_frame_eq : operatorNewArrayNothrow_hints.frameSize = 0 := by decide
private theorem operatorNewAligned_cc_eq : operatorNewAligned_cc = aapcs64CallConv 2 1 0 0 false := by decide
private theorem operatorNewAligned_frame_eq : operatorNewAligned_hints.frameSize = 16 := by decide
private theorem operatorNewAlignedNothrow_cc_eq : operatorNewAlignedNothrow_cc = aapcs64CallConv 2 1 0 0 false := by decide
private theorem operatorNewAlignedNothrow_frame_eq : operatorNewAlignedNothrow_hints.frameSize = 0 := by decide
private theorem operatorNewArrayAlignedNothrow_cc_eq : operatorNewArrayAlignedNothrow_cc = aapcs64CallConv 2 1 0 0 false := by decide
private theorem operatorNewArrayAlignedNothrow_frame_eq : operatorNewArrayAlignedNothrow_hints.frameSize = 0 := by decide

private theorem wp_operator_new_nothrow_v5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail mallocStack : Nat}
    {entryAddr : BitVec 64} {abPred : (AllocaId → BitVec 64) → Prop}
    (hmalloc : AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocNonOomSpec heap block physAvail slotsAvail mallocStack))
    (hCc : ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false))
    (xs : List (BitVec 64)) (hLen : xs.length = 1) :
    (ctx ∗ cxxNewPre heap physAvail slotsAvail xs) ⊢
      wpProgCall arm64V4Arch .erased
        (Arm64ExtCallee.progOf 1 0 operatorNewNothrow_l2 abPred)
        (Arm64ExtCallee.envCtxOf 1 entryAddr
          [Arm64ExtCallee.ofAbiCallOk (ccTable := ccTable) 0 1 1 1 (pl.symAddr "malloc")
            (mallocPre heap physAvail slotsAvail) (mallocPost heap block physAvail slotsAvail)
            (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hmalloc hCc])
        { tlsBase := 0#64 } (fun o _ => onExit o) 1 0
        (xs.map (Val.int .w64))
        (fun rets => matchGprList 1 rets (cxxNewPost heap block physAvail slotsAvail xs)) := by
  rcases xs with _ | ⟨sz, _ | _⟩ <;> try simp at hLen
  dsimp only [List.map, cxxNewPre]
  refine Entails.trans (sepConj_elim_right ctx _) ?_
  refine pure_sepConj_elim_left fun ⟨hmax, hphys, hslots⟩ => ?_
  prog_inline; intro ab _; prog_steps
  prog_ext_call! => ptr
  · have hreq := clamp_ult_toNat sz
    have hreq1 : 1 ≤ (if (1#64 : BitVec 64).ult sz = true then sz else 1#64).toNat := by omega
    exact ⟨hreq1, by omega, by rwa [hreq], by rwa [hreq]⟩
  · have hreq := clamp_ult_toNat sz
    dsimp only [matchGprList, cxxNewPost, mallocPost]
    rw [hreq, sepConj_emp]
    exact Entails.refl _

private theorem wp_operator_new_aligned_nothrow_v5 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {ccTable : CallConvTable Arm64Loc}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedStack : Nat}
    {entryAddr : BitVec 64} {abPred : (AllocaId → BitVec 64) → Prop}
    (haligned : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq alignedStack))
    (hCc : ccTable.lookup 1 = some (aapcs64CallConv 2 1 0 0 false))
    (xs : List (BitVec 64)) (hLen : xs.length = 2) :
    (ctx ∗ cxxNewAlignedPre heap physAvail slotsAvail maxReq xs) ⊢
      wpProgCall arm64V4Arch .erased
        (Arm64ExtCallee.progOf 1 0 operatorNewAlignedNothrow_l2 abPred)
        (Arm64ExtCallee.envCtxOf 1 entryAddr
          [Arm64ExtCallee.ofAbiCallOk (ccTable := ccTable) 0 1 2 1 (pl.symAddr "aligned_alloc")
            (alignedAllocPre heap physAvail slotsAvail maxReq)
            (alignedAllocPost heap block physAvail slotsAvail)
            (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) haligned hCc])
        { tlsBase := 0#64 } (fun o _ => onExit o) 1 0
        (xs.map (Val.int .w64))
        (fun rets => matchGprList 1 rets (cxxNewAlignedPost heap block physAvail slotsAvail xs)) := by
  rcases xs with _ | ⟨sz, _ | ⟨al, _ | _⟩⟩ <;> try simp at hLen
  dsimp only [List.map, cxxNewAlignedPre]
  refine Entails.trans (sepConj_elim_right ctx _) ?_
  refine pure_sepConj_elim_left fun ⟨halign, hmax, hphys, hslots⟩ => ?_
  prog_inline; intro ab _; prog_steps
  prog_ext_call! => ptr
  · have hreq := clamp_ult_toNat sz
    have hreq1 : 1 ≤ (if (1#64 : BitVec 64).ult sz = true then sz else 1#64).toNat := by omega
    exact ⟨halign, hreq1, by omega, by rwa [hreq], by rwa [hreq]⟩
  · have hreq := clamp_ult_toNat sz
    dsimp only [matchGprList, cxxNewAlignedPost, alignedAllocPost]
    rw [hreq, sepConj_emp]
    exact Entails.refl _

private theorem tailcall_jump26_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {targetSym : String}
    {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0 = none)
    (hcallee : AbiCallOk onExit (pl.symAddr targetSym) ctx spec)
    (hrel : relocSiteAt atom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym targetSym false, addend := 0 } := by decide)
    (hw0 : (word32OfBytesLE atom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx spec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  have hpc : pl.atomAddr atom.id = pl.atomAddr atom.id + BitVec.ofNat 64 0 := by simp
  rw [hpc]
  refine tail_atom_jump26_addend
    (r := { offset := 0, kind := .jump26, target := .sym targetSym false, addend := 0 })
    hcode hrel rfl rfl hw0 halign hsp (Nat.le_refl _) ?_
  simpa [LinkPlacement.callTargetAddend_noVeneer pl atom.id 0 _ 0 hven,
    LinkPlacement.resolveTarget] using hcallee

public section

/-! ## 3. Unaligned `operator new` / `operator new[]` (4 Atoms) -/

/-- `_Znwm` (`operator new(unsigned long)`): clamps `size == 0` to `1`, calls `malloc`, and
    returns the non-null pointer without reaching `abort`. -/
theorem operator_new_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail mallocStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded operator_newAtom pl)
    (hven : pl.veneerAt operator_newAtom.id 0x10 = none)
    (hmalloc : AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocNonOomSpec heap block physAvail slotsAvail mallocStack)) :
    AbiCallOk onExit (pl.atomAddr operator_newAtom.id) ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail (mallocStack + 16)) :=
  abiCallOk_of_midFn_ext (ccTable := operatorNew_ccTable) 1 0 1 1 operatorNew_l2
    [Arm64ExtCallee.ofAbiCallOk 0 1 1 1 (pl.symAddr "malloc")
      (mallocPre heap physAvail slotsAvail) (mallocPost heap block physAvail slotsAvail)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hmalloc]
    (mallocStack + 16)
    (cxxNewPre heap physAvail slotsAvail) (cxxNewPost heap block physAvail slotsAvail)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls => by
      have hL := operatorNew_lowerSoundWith_liveVeneers onExit pl ctx envCtx
        mallocStack (fun d => Arm64ExtCallee.stackOf 1 (mallocStack + 16) _ d.sym)
        hcode (atomLiveVeneersLoaded_of_single_none operator_newAtom operatorNew_hints pl 0x10 hven)
        (fun d hd => by
          simp only [operatorNew_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; exact Nat.le_refl _)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by
          simp only [operatorNew_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, LinkPlacement.resolveTarget, LinkPlacement.targetBase]⟩)
      simpa [operatorNew_cc_eq, operatorNew_frame_eq, Nat.add_comm] using hL)
    (fun xs hLen => by
      rcases xs with _ | ⟨sz, _ | _⟩ <;> try simp at hLen
      dsimp only [List.map, cxxNewPre]
      refine Entails.trans (sepConj_elim_right ctx _) ?_
      refine pure_sepConj_elim_left fun ⟨hmax, hphys, hslots⟩ => ?_
      prog_inline; intro ab _; prog_steps
      prog_ext_call! => ptr
      · have hreq := clamp_ult_toNat sz
        have hreq1 : 1 ≤ (if (1#64 : BitVec 64).ult sz = true then sz else 1#64).toNat := by omega
        exact ⟨hreq1, by omega, by rwa [hreq], by rwa [hreq]⟩
      · rw [sepConj_emp]
        refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_al, hptr_va, hptr_64⟩ => ?_
        prog_steps
        simp only [beq_false_of_ne hptr_nz, Bool.false_eq_true, ↓reduceIte]
        prog_steps
        dsimp only [matchGprList, cxxNewPost]
        have hreq := clamp_ult_toNat sz
        rw [hreq] at hptr_va hptr_64 ⊢
        exact pure_sepConj_intro_left ⟨hptr_nz, hptr_al, hptr_va, hptr_64⟩ (Entails.refl _))

#derive_fn_specs sym "_Znwm" from operator_new_atom_ok as operator_new_sym_ok

/-- `_Znam` (`operator new[](unsigned long)`): 1-instruction `b _Znwm` tail-call trampoline. -/
theorem operator_new_array_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail newStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded operator_new_arrayAtom pl)
    (hven : pl.veneerAt operator_new_arrayAtom.id 0 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.atomAddr operator_new_arrayAtom.id) ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack) :=
  tailcall_jump26_atom_ok hcode hven hnew

#derive_fn_specs sym "_Znam" from operator_new_array_atom_ok as operator_new_array_sym_ok

/-- `_ZnwmRKSt9nothrow_t` (`operator new(unsigned long, std::nothrow_t const&)`):
    clamps `size == 0` to `1` and tail-calls `malloc`. -/
theorem operator_new_nothrow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail mallocStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_newAtom pl)
    (hven : pl.veneerAt cxx_abi_operator_newAtom.id 0x08 = none)
    (hmalloc : AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocNonOomSpec heap block physAvail slotsAvail mallocStack)) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_newAtom.id) ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail mallocStack) :=
  abiCallOk_of_midFn_ext (ccTable := operatorNewNothrow_ccTable) 1 0 1 1 operatorNewNothrow_l2
    [Arm64ExtCallee.ofAbiCallOk 0 1 1 1 (pl.symAddr "malloc")
      (mallocPre heap physAvail slotsAvail) (mallocPost heap block physAvail slotsAvail)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hmalloc]
    mallocStack
    (cxxNewPre heap physAvail slotsAvail) (cxxNewPost heap block physAvail slotsAvail)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls => by
      have hL := operatorNewNothrow_lowerSoundWith onExit pl ctx envCtx
        mallocStack (fun d => Arm64ExtCallee.stackOf 1 mallocStack _ d.sym)
        hcode (atomVeneersLoaded_of_single_none cxx_abi_operator_newAtom pl 0x08 hven)
        (fun d hd => by
          simp only [operatorNewNothrow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; exact Nat.le_refl _)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by
          simp only [operatorNewNothrow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, LinkPlacement.resolveTarget, LinkPlacement.targetBase]⟩)
      simpa [operatorNewNothrow_cc_eq, operatorNewNothrow_frame_eq] using hL)
    (wp_operator_new_nothrow_v5 hmalloc (by decide))

#derive_fn_specs sym "_ZnwmRKSt9nothrow_t" from operator_new_nothrow_atom_ok as operator_new_nothrow_sym_ok

/-- `_ZnamRKSt9nothrow_t` (`operator new[](unsigned long, std::nothrow_t const&)`):
    clamps `size == 0` to `1` and tail-calls `malloc`. -/
theorem operator_new_array_nothrow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail mallocStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_new_arrayAtom pl)
    (hven : pl.veneerAt cxx_abi_operator_new_arrayAtom.id 0x08 = none)
    (hmalloc : AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocNonOomSpec heap block physAvail slotsAvail mallocStack)) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_new_arrayAtom.id) ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail mallocStack) :=
  abiCallOk_of_midFn_ext (ccTable := operatorNewArrayNothrow_ccTable) 1 0 1 1 operatorNewArrayNothrow_l2
    [Arm64ExtCallee.ofAbiCallOk 0 1 1 1 (pl.symAddr "malloc")
      (mallocPre heap physAvail slotsAvail) (mallocPost heap block physAvail slotsAvail)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hmalloc]
    mallocStack
    (cxxNewPre heap physAvail slotsAvail) (cxxNewPost heap block physAvail slotsAvail)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls => by
      have hL := operatorNewArrayNothrow_lowerSoundWith onExit pl ctx envCtx
        mallocStack (fun d => Arm64ExtCallee.stackOf 1 mallocStack _ d.sym)
        hcode (atomVeneersLoaded_of_single_none cxx_abi_operator_new_arrayAtom pl 0x08 hven)
        (fun d hd => by
          simp only [operatorNewArrayNothrow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; exact Nat.le_refl _)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by
          simp only [operatorNewArrayNothrow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, LinkPlacement.resolveTarget, LinkPlacement.targetBase]⟩)
      simpa [operatorNewArrayNothrow_cc_eq, operatorNewArrayNothrow_frame_eq] using hL)
    (wp_operator_new_nothrow_v5 hmalloc (by decide))

#derive_fn_specs sym "_ZnamRKSt9nothrow_t" from operator_new_array_nothrow_atom_ok as operator_new_array_nothrow_sym_ok

/-! ## 4. Aligned `operator new` / `operator new[]` (4 Atoms) -/

/-- `_ZnwmSt11align_val_t` (`operator new(unsigned long, std::align_val_t)`):
    swaps `(size, align)` to `(align, max size 1)`, calls `aligned_alloc`, and returns
    the non-null aligned pointer without reaching `abort`. -/
theorem operator_new_aligned_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_new_s5Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_new_s5Atom.id 0x18 = none)
    (haligned : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq alignedStack)) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_new_s5Atom.id) ctx
      (cxxNewAlignedNonOomSpec heap block physAvail slotsAvail maxReq (alignedStack + 16)) :=
  abiCallOk_of_midFn_ext (ccTable := operatorNewAligned_ccTable) 1 0 2 1 operatorNewAligned_l2
    [Arm64ExtCallee.ofAbiCallOk 0 1 2 1 (pl.symAddr "aligned_alloc")
      (alignedAllocPre heap physAvail slotsAvail maxReq)
      (alignedAllocPost heap block physAvail slotsAvail)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) haligned]
    (alignedStack + 16)
    (cxxNewAlignedPre heap physAvail slotsAvail maxReq)
    (cxxNewAlignedPost heap block physAvail slotsAvail)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls => by
      have hL := operatorNewAligned_lowerSoundWith_liveVeneers onExit pl ctx envCtx
        alignedStack (fun d => Arm64ExtCallee.stackOf 1 (alignedStack + 16) _ d.sym)
        hcode (atomLiveVeneersLoaded_of_single_none cxx_abi_operator_new_s5Atom operatorNewAligned_hints pl 0x18 hven)
        (fun d hd => by
          simp only [operatorNewAligned_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; exact Nat.le_refl _)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by
          simp only [operatorNewAligned_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, LinkPlacement.resolveTarget, LinkPlacement.targetBase]⟩)
      simpa [operatorNewAligned_cc_eq, operatorNewAligned_frame_eq, Nat.add_comm] using hL)
    (fun xs hLen => by
      rcases xs with _ | ⟨sz, _ | ⟨al, _ | _⟩⟩ <;> try simp at hLen
      dsimp only [List.map, cxxNewAlignedPre]
      refine Entails.trans (sepConj_elim_right ctx _) ?_
      refine pure_sepConj_elim_left fun ⟨halign, hmax, hphys, hslots⟩ => ?_
      prog_inline; intro ab _; prog_steps
      prog_ext_call! => ptr
      · have hreq := clamp_ult_toNat sz
        have hreq1 : 1 ≤ (if (1#64 : BitVec 64).ult sz = true then sz else 1#64).toNat := by omega
        exact ⟨halign, hreq1, by omega, by rwa [hreq], by rwa [hreq]⟩
      · rw [sepConj_emp]
        refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_al16, hptr_al, hptr_va, hptr_64⟩ => ?_
        prog_steps
        simp only [beq_false_of_ne hptr_nz, Bool.false_eq_true, ↓reduceIte]
        prog_steps
        dsimp only [matchGprList, cxxNewAlignedPost]
        have hreq := clamp_ult_toNat sz
        rw [hreq] at hptr_va hptr_64 ⊢
        exact pure_sepConj_intro_left ⟨hptr_nz, hptr_al16, hptr_al, hptr_va, hptr_64⟩ (Entails.refl _))

#derive_fn_specs sym "_ZnwmSt11align_val_t" from operator_new_aligned_atom_ok as operator_new_aligned_sym_ok

/-- `_ZnamSt11align_val_t` (`operator new[](unsigned long, std::align_val_t)`):
    1-instruction `b _ZnwmSt11align_val_t` tail-call trampoline. -/
theorem operator_new_array_aligned_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq newStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_new_array_s6Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_new_array_s6Atom.id 0 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_ZnwmSt11align_val_t") ctx
      (cxxNewAlignedNonOomSpec heap block physAvail slotsAvail maxReq newStack)) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_new_array_s6Atom.id) ctx
      (cxxNewAlignedNonOomSpec heap block physAvail slotsAvail maxReq newStack) :=
  tailcall_jump26_atom_ok hcode hven hnew

#derive_fn_specs sym "_ZnamSt11align_val_t" from operator_new_array_aligned_atom_ok as operator_new_array_aligned_sym_ok

/-- `_ZnwmSt11align_val_tRKSt9nothrow_t`
    (`operator new(unsigned long, std::align_val_t, std::nothrow_t const&)`):
    swaps `(size, align)` to `(align, max size 1)` and tail-calls `aligned_alloc`. -/
theorem operator_new_aligned_nothrow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_new_s7Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_new_s7Atom.id 0x10 = none)
    (haligned : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq alignedStack)) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_new_s7Atom.id) ctx
      (cxxNewAlignedNonOomSpec heap block physAvail slotsAvail maxReq alignedStack) :=
  abiCallOk_of_midFn_ext (ccTable := operatorNewAlignedNothrow_ccTable) 1 0 2 1 operatorNewAlignedNothrow_l2
    [Arm64ExtCallee.ofAbiCallOk 0 1 2 1 (pl.symAddr "aligned_alloc")
      (alignedAllocPre heap physAvail slotsAvail maxReq)
      (alignedAllocPost heap block physAvail slotsAvail)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) haligned]
    alignedStack
    (cxxNewAlignedPre heap physAvail slotsAvail maxReq)
    (cxxNewAlignedPost heap block physAvail slotsAvail)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls => by
      have hL := operatorNewAlignedNothrow_lowerSoundWith onExit pl ctx envCtx
        alignedStack (fun d => Arm64ExtCallee.stackOf 1 alignedStack _ d.sym)
        hcode (atomVeneersLoaded_of_single_none cxx_abi_operator_new_s7Atom pl 0x10 hven)
        (fun d hd => by
          simp only [operatorNewAlignedNothrow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; exact Nat.le_refl _)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by
          simp only [operatorNewAlignedNothrow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, LinkPlacement.resolveTarget, LinkPlacement.targetBase]⟩)
      simpa [operatorNewAlignedNothrow_cc_eq, operatorNewAlignedNothrow_frame_eq] using hL)
    (wp_operator_new_aligned_nothrow_v5 haligned (by decide))

#derive_fn_specs sym "_ZnwmSt11align_val_tRKSt9nothrow_t" from operator_new_aligned_nothrow_atom_ok as operator_new_aligned_nothrow_sym_ok

/-- `_ZnamSt11align_val_tRKSt9nothrow_t`
    (`operator new[](unsigned long, std::align_val_t, std::nothrow_t const&)`):
    swaps `(size, align)` to `(align, max size 1)` and tail-calls `aligned_alloc`. -/
theorem operator_new_array_aligned_nothrow_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_new_array_s8Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_new_array_s8Atom.id 0x10 = none)
    (haligned : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq alignedStack)) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_new_array_s8Atom.id) ctx
      (cxxNewAlignedNonOomSpec heap block physAvail slotsAvail maxReq alignedStack) :=
  abiCallOk_of_midFn_ext (ccTable := operatorNewArrayAlignedNothrow_ccTable) 1 0 2 1
    operatorNewArrayAlignedNothrow_l2
    [Arm64ExtCallee.ofAbiCallOk 0 1 2 1 (pl.symAddr "aligned_alloc")
      (alignedAllocPre heap physAvail slotsAvail maxReq)
      (alignedAllocPost heap block physAvail slotsAvail)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) haligned]
    alignedStack
    (cxxNewAlignedPre heap physAvail slotsAvail maxReq)
    (cxxNewAlignedPost heap block physAvail slotsAvail)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun envCtx _ _ _ hEnvCalls => by
      have hL := operatorNewArrayAlignedNothrow_lowerSoundWith onExit pl ctx envCtx
        alignedStack (fun d => Arm64ExtCallee.stackOf 1 alignedStack _ d.sym)
        hcode (atomVeneersLoaded_of_single_none cxx_abi_operator_new_array_s8Atom pl 0x10 hven)
        (fun d hd => by
          simp only [operatorNewArrayAlignedNothrow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; exact Nat.le_refl _)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by
          simp only [operatorNewArrayAlignedNothrow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          exact ⟨rfl, rfl, by simp [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk, LinkPlacement.resolveTarget, LinkPlacement.targetBase]⟩)
      simpa [operatorNewArrayAlignedNothrow_cc_eq, operatorNewArrayAlignedNothrow_frame_eq] using hL)
    (wp_operator_new_aligned_nothrow_v5 haligned (by decide))

#derive_fn_specs sym "_ZnamSt11align_val_tRKSt9nothrow_t" from operator_new_array_aligned_nothrow_atom_ok as operator_new_array_aligned_nothrow_sym_ok

/-! ## 5. All 12 `operator delete` / `operator delete[]` Overloads -/

/-- Generic 1-instruction `b free` tail-call lifter for any `operator delete` / `operator delete[]`
    trampoline atom. Works for ANY `free` contract `spec : AbiSpec` (both `freeSpec` and
    `freeNullSpec`, or custom allocator contracts). -/
theorem cxx_delete_tailcall_free_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec)
    (hrel : relocSiteAt atom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym "free" false, addend := 0 } := by decide)
    (hw0 : (word32OfBytesLE atom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx spec :=
  tailcall_jump26_atom_ok hcode hven hfree hrel hw0 halign

/-- `_ZdlPv` (`operator delete(void*)`). -/
theorem operator_delete_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded operator_deleteAtom pl)
    (hven : pl.veneerAt operator_deleteAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr operator_deleteAtom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdlPv"]
theorem operator_delete_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdlPv" = pl.atomAddr operator_deleteAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded operator_deleteAtom pl)
    (hven : pl.veneerAt operator_deleteAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdlPv") ctx spec :=
  hsym ▸ operator_delete_atom_ok hcode hven hfree

/-- `_ZdlPvm` (`operator delete(void*, unsigned long)`). -/
theorem operator_delete_sized_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_deleteAtom pl)
    (hven : pl.veneerAt cxx_abi_operator_deleteAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_deleteAtom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdlPvm"]
theorem operator_delete_sized_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdlPvm" = pl.atomAddr cxx_abi_operator_deleteAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_deleteAtom pl)
    (hven : pl.veneerAt cxx_abi_operator_deleteAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx spec :=
  hsym ▸ operator_delete_sized_atom_ok hcode hven hfree

/-- `_ZdaPv` (`operator delete[](void*)`). -/
theorem operator_delete_array_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded operator_delete_arrayAtom pl)
    (hven : pl.veneerAt operator_delete_arrayAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr operator_delete_arrayAtom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdaPv"]
theorem operator_delete_array_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdaPv" = pl.atomAddr operator_delete_arrayAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded operator_delete_arrayAtom pl)
    (hven : pl.veneerAt operator_delete_arrayAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdaPv") ctx spec :=
  hsym ▸ operator_delete_array_atom_ok hcode hven hfree

/-- `_ZdaPvm` (`operator delete[](void*, unsigned long)`). -/
theorem operator_delete_array_sized_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_arrayAtom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_arrayAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_arrayAtom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdaPvm"]
theorem operator_delete_array_sized_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdaPvm" = pl.atomAddr cxx_abi_operator_delete_arrayAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_arrayAtom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_arrayAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdaPvm") ctx spec :=
  hsym ▸ operator_delete_array_sized_atom_ok hcode hven hfree

/-- `_ZdlPvRKSt9nothrow_t` (`operator delete(void*, std::nothrow_t const&)`). -/
theorem operator_delete_nothrow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s13Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s13Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_s13Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdlPvRKSt9nothrow_t"]
theorem operator_delete_nothrow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdlPvRKSt9nothrow_t" = pl.atomAddr cxx_abi_operator_delete_s13Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s13Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s13Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvRKSt9nothrow_t") ctx spec :=
  hsym ▸ operator_delete_nothrow_atom_ok hcode hven hfree

/-- `_ZdaPvRKSt9nothrow_t` (`operator delete[](void*, std::nothrow_t const&)`). -/
theorem operator_delete_array_nothrow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s14Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s14Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_array_s14Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdaPvRKSt9nothrow_t"]
theorem operator_delete_array_nothrow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdaPvRKSt9nothrow_t" = pl.atomAddr cxx_abi_operator_delete_array_s14Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s14Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s14Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdaPvRKSt9nothrow_t") ctx spec :=
  hsym ▸ operator_delete_array_nothrow_atom_ok hcode hven hfree

/-- `_ZdlPvSt11align_val_t` (`operator delete(void*, std::align_val_t)`). -/
theorem operator_delete_aligned_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s15Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s15Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_s15Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdlPvSt11align_val_t"]
theorem operator_delete_aligned_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdlPvSt11align_val_t" = pl.atomAddr cxx_abi_operator_delete_s15Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s15Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s15Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvSt11align_val_t") ctx spec :=
  hsym ▸ operator_delete_aligned_atom_ok hcode hven hfree

/-- `_ZdaPvSt11align_val_t` (`operator delete[](void*, std::align_val_t)`). -/
theorem operator_delete_array_aligned_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s16Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s16Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_array_s16Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdaPvSt11align_val_t"]
theorem operator_delete_array_aligned_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdaPvSt11align_val_t" = pl.atomAddr cxx_abi_operator_delete_array_s16Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s16Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s16Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdaPvSt11align_val_t") ctx spec :=
  hsym ▸ operator_delete_array_aligned_atom_ok hcode hven hfree

/-- `_ZdlPvmSt11align_val_t` (`operator delete(void*, unsigned long, std::align_val_t)`). -/
theorem operator_delete_sized_aligned_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s17Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s17Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_s17Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdlPvmSt11align_val_t"]
theorem operator_delete_sized_aligned_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdlPvmSt11align_val_t" = pl.atomAddr cxx_abi_operator_delete_s17Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s17Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s17Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvmSt11align_val_t") ctx spec :=
  hsym ▸ operator_delete_sized_aligned_atom_ok hcode hven hfree

/-- `_ZdaPvmSt11align_val_t` (`operator delete[](void*, unsigned long, std::align_val_t)`). -/
theorem operator_delete_array_sized_aligned_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s18Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s18Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_array_s18Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdaPvmSt11align_val_t"]
theorem operator_delete_array_sized_aligned_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdaPvmSt11align_val_t" = pl.atomAddr cxx_abi_operator_delete_array_s18Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s18Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s18Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdaPvmSt11align_val_t") ctx spec :=
  hsym ▸ operator_delete_array_sized_aligned_atom_ok hcode hven hfree

/-- `_ZdlPvSt11align_val_tRKSt9nothrow_t`
    (`operator delete(void*, std::align_val_t, std::nothrow_t const&)`). -/
theorem operator_delete_aligned_nothrow_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s19Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s19Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_s19Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdlPvSt11align_val_tRKSt9nothrow_t"]
theorem operator_delete_aligned_nothrow_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdlPvSt11align_val_tRKSt9nothrow_t" =
      pl.atomAddr cxx_abi_operator_delete_s19Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s19Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s19Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvSt11align_val_tRKSt9nothrow_t") ctx spec :=
  hsym ▸ operator_delete_aligned_nothrow_atom_ok hcode hven hfree

/-- `_ZdaPvSt11align_val_tRKSt9nothrow_t`
    (`operator delete[](void*, std::align_val_t, std::nothrow_t const&)`). -/
theorem operator_delete_array_aligned_nothrow_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s20Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s20Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_array_s20Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdaPvSt11align_val_tRKSt9nothrow_t"]
theorem operator_delete_array_aligned_nothrow_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdaPvSt11align_val_tRKSt9nothrow_t" =
      pl.atomAddr cxx_abi_operator_delete_array_s20Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s20Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s20Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdaPvSt11align_val_tRKSt9nothrow_t") ctx spec :=
  hsym ▸ operator_delete_array_aligned_nothrow_atom_ok hcode hven hfree

end

end VerifiedLibraries.CxxAbi
