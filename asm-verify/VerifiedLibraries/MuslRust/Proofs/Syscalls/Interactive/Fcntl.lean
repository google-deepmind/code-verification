/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Pure.Interactive
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomBridge
import VerifiedLibraries.MuslRust.Generated.FcntlDecomp

/-!
# Interactive Musl `fcntl` (`VerifiedLibraries.MuslRust.Proofs.Syscalls.Interactive.Fcntl`)

Placement-generic ProofLib V5 (`MidProg`) proofs for musl `fcntl` (`fcntlAtom` via `FcntlDecomp`):
- Unified `fcntlCtx` and `FcntlPlacement`
- Two generic V5 cores (`F_DUPFD_CLOEXEC` at `0x64`+`0x84` -> `0x8c`, and generic `F_GETFD`/`F_SETFD`/`F_GETFL` at `0xa8` -> `0xac`)
- All 8 concrete theorems:
  - `fcntl_dupfd_cloexec_stdin_from3_sym_ok`
  - `fcntl_stdio_getfd_sym_ok`, `fcntl_stdio_setfd_sym_ok`
  - `fcntl_file_getfd_sym_ok`, `fcntl_file_setfd_sym_ok`
  - `fcntl_stdio_getfl_0_sym_ok`, `fcntl_stdio_getfl_fd_sym_ok`, `fcntl_file_getfl_sym_ok`
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Interactive

open Arm64 Arm64.Obj Arm64.Process AsmCore
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.V4

/-! ## 1. Public Context & Placement -/

public section

/-- Loaded code atoms for musl `fcntl` (`fcntlAtom` and `__syscall_ret`). -/
@[expose] def fcntlCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded fcntlAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl

instance instSepPersistentFcntlCtx (pl : LinkPlacement) :
    SepPersistent (fcntlCtx pl) := by
  unfold fcntlCtx; infer_instance

/-- Placement hypotheses for musl `fcntl` (live `__syscall_ret` call sites at `0x8c` and `0xac`). -/
@[expose] def FcntlPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "fcntl" = pl.atomAddr fcntlAtom.id ∧
  pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id ∧
  pl.veneerAt fcntlAtom.id 0x8c = none ∧
  pl.veneerAt fcntlAtom.id 0xac = none

end -- public section

/-! ## 2. Dead-Relocation Masking & Shared V5 Lowering -/

private def fcntlMaskReloc (r : RelocSite) : RelocSite :=
  if r.offset == 0xd0 then { r with target := .sym "__fcntl_dead_d0" false }
  else if r.offset == 0xd4 then { r with target := .sym "__fcntl_dead_d4" false }
  else if r.offset == 0x124 then { r with target := .sym "__fcntl_dead_124" false }
  else if r.offset == 0x154 then { r with target := .sym "__fcntl_dead_154" false }
  else r

private def fcntlMaskedAtom : CodeAtom :=
  { fcntlAtom with relocs := fcntlAtom.relocs.map fcntlMaskReloc }

private def fcntlMaskPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    symAddr := fun s =>
      if s == "__fcntl_dead_d0" then (pl.veneerAt fcntlAtom.id 0xd0).getD (pl.symAddr "__syscall_cp")
      else if s == "__fcntl_dead_d4" then (pl.veneerAt fcntlAtom.id 0xd4).getD (pl.symAddr "__syscall_ret")
      else if s == "__fcntl_dead_124" then (pl.veneerAt fcntlAtom.id 0x124).getD (pl.symAddr "__syscall_ret")
      else if s == "__fcntl_dead_154" then (pl.veneerAt fcntlAtom.id 0x154).getD (pl.symAddr "__syscall_ret")
      else pl.symAddr s
    veneerAt := fun id off =>
      if id == fcntlAtom.id && (off == 0xd0 || off == 0xd4 || off == 0x124 || off == 0x154) then none
      else pl.veneerAt id off }

private theorem fcntlAtom_relocs_eq :
    fcntlAtom.relocs =
      [ { offset := 0x8c, kind := .call26, target := .sym "__syscall_ret" false, addend := 0 },
        { offset := 0xac, kind := .call26, target := .sym "__syscall_ret" false, addend := 0 },
        { offset := 0xd0, kind := .call26, target := .sym "__syscall_cp" false, addend := 0 },
        { offset := 0xd4, kind := .call26, target := .sym "__syscall_ret" false, addend := 0 },
        { offset := 0x124, kind := .call26, target := .sym "__syscall_ret" false, addend := 0 },
        { offset := 0x154, kind := .call26, target := .sym "__syscall_ret" false, addend := 0 } ] := by
  decide

private theorem fcntlMaskReloc_offset (r : RelocSite) : (fcntlMaskReloc r).offset = r.offset := by
  unfold fcntlMaskReloc; repeat (split <;> first | rfl | skip)

private theorem relocSiteAt_map_fcntlMask (rs : List RelocSite) (off : Nat) :
    relocSiteAt (rs.map fcntlMaskReloc) off = (relocSiteAt rs off).map fcntlMaskReloc := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
      simp only [List.map, relocSiteAt, List.find?, fcntlMaskReloc_offset]
      split <;> first | rfl | exact ih

private theorem fcntl_relocs_call26 (r : RelocSite) (h : r ∈ fcntlAtom.relocs) :
    r.kind = .call26 := by
  rw [fcntlAtom_relocs_eq] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem fcntlMasked_relocs_call26 (r : RelocSite) (h : r ∈ fcntlMaskedAtom.relocs) :
    r.kind = .call26 := by
  dsimp only [fcntlMaskedAtom] at h; rw [fcntlAtom_relocs_eq] at h
  simp only [List.map, fcntlMaskReloc, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem relaxable_none_of_call26 {atom : CodeAtom}
    (hcall : ∀ r ∈ atom.relocs, r.kind = .call26) (off : Nat) :
    relaxableAdrpAddAt atom off = none ∧
    relaxableGotPairAt atom off = none ∧
    relaxableTlsIePairAt atom off = none := by
  have hKind : ∀ r, relocSiteAt atom.relocs off = some r → r.kind = .call26 :=
    fun r h => hcall r (relocSiteAt_some h).1
  refine ⟨?_, ?_, ?_⟩
  · unfold relaxableAdrpAddAt; cases h : relocSiteAt atom.relocs off with | none => rfl | some r => simp [hKind r h]
  · unfold relaxableGotPairAt; cases h : relocSiteAt atom.relocs off with | none => rfl | some r => simp [hKind r h]
  · unfold relaxableTlsIePairAt; cases h : relocSiteAt atom.relocs off with | none => rfl | some r => simp [hKind r h]

private theorem fcntl_singleReloc_mask (pl : LinkPlacement) (pc : BitVec 64) (off : Nat)
    (w0 wElf : BitVec 32) {r : RelocSite} (hr : relocSiteAt fcntlAtom.relocs off = some r) :
    singleRelocRealizesWord fcntlAtom.id pl pc off w0 wElf r =
      singleRelocRealizesWord fcntlAtom.id (fcntlMaskPl pl) pc off w0 wElf (fcntlMaskReloc r) := by
  have ⟨hMem, hOffEq⟩ := relocSiteAt_some hr
  subst hOffEq
  rw [fcntlAtom_relocs_eq] at hMem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [fcntlMaskReloc, singleRelocRealizesWord, LinkPlacement.resolveTarget,
      LinkPlacement.isUndefWeakTarget, fcntlMaskPl, beq_self_eq_true, Bool.true_and,
      Bool.true_or, Bool.or_true, ite_true]
    try (cases pl.veneerAt fcntlAtom.id _ <;> simp [Option.getD])

private theorem fcntl_realizesWords_mask (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords fcntlAtom pl base n off atomRest sliceRest =
      codeAtomRealizesWords fcntlMaskedAtom (fcntlMaskPl pl) base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
      simp only [codeAtomRealizesWords, fcntlMaskedAtom, relocSiteAt_map_fcntlMask]
      cases h : relocSiteAt fcntlAtom.relocs off with
      | none => rfl
      | some r => exact fcntl_singleReloc_mask pl _ off _ _ h
  | k + 2, off, atomRest, sliceRest => by
      have ⟨ha1, hg1, ht1⟩ := relaxable_none_of_call26 fcntl_relocs_call26 off
      have ⟨ha2, hg2, ht2⟩ := relaxable_none_of_call26 fcntlMasked_relocs_call26 off
      have h2 := fcntl_realizesWords_mask pl base (k + 1) (off + 4) (atomRest.drop 4) (sliceRest.drop 4)
      have hId : fcntlMaskedAtom.id = fcntlAtom.id := rfl
      have hRelM : fcntlMaskedAtom.relocs = fcntlAtom.relocs.map fcntlMaskReloc := rfl
      simp only [codeAtomRealizesWords, ha1, hg1, ht1, ha2, hg2, ht2]
      rw [hId, hRelM, relocSiteAt_map_fcntlMask, h2]
      cases h : relocSiteAt fcntlAtom.relocs off with
      | none => rfl
      | some r =>
          simp only [Option.map_some, fcntl_singleReloc_mask pl _ off _ _ h]

private theorem fcntl_codeAtom_mask (pl : LinkPlacement) :
    CodeAtomLoaded fcntlAtom pl ⊢ CodeAtomLoaded fcntlMaskedAtom (fcntlMaskPl pl) := by
  have hRelAll : fcntlAtom.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ fcntlAtom.bytes.length)) =
      fcntlMaskedAtom.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ fcntlAtom.bytes.length)) := by
    simp only [fcntlMaskedAtom, List.all_map, Function.comp_def, fcntlMaskReloc_offset]
  have hSlice : ∀ slice, codeAtomRealizesSlice fcntlAtom pl slice =
      codeAtomRealizesSlice fcntlMaskedAtom (fcntlMaskPl pl) slice := by
    intro slice
    unfold codeAtomRealizesSlice
    have hAtomId : fcntlMaskedAtom.id = fcntlAtom.id := rfl
    have hBytes : fcntlMaskedAtom.bytes = fcntlAtom.bytes := rfl
    have hAlign : fcntlMaskedAtom.align = fcntlAtom.align := rfl
    have hAddr : (fcntlMaskPl pl).atomAddr fcntlAtom.id = pl.atomAddr fcntlAtom.id := rfl
    simp only [hAtomId, hBytes, hAlign, hAddr]
    rw [hRelAll, fcntl_realizesWords_mask pl (pl.atomAddr fcntlAtom.id)
      (fcntlAtom.bytes.length / 4) 0 fcntlAtom.bytes slice]
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  have hAddr : (fcntlMaskPl pl).atomAddr fcntlMaskedAtom.id = pl.atomAddr fcntlAtom.id := rfl
  rw [hAddr, ← hSlice slice]
  exact Entails.rfl

private theorem fcntlMaskedAtom_relocs_eq :
    fcntlMaskedAtom.relocs =
      [ { offset := 0x8c, kind := .call26, target := .sym "__syscall_ret" false, addend := 0 },
        { offset := 0xac, kind := .call26, target := .sym "__syscall_ret" false, addend := 0 },
        { offset := 0xd0, kind := .call26, target := .sym "__fcntl_dead_d0" false, addend := 0 },
        { offset := 0xd4, kind := .call26, target := .sym "__fcntl_dead_d4" false, addend := 0 },
        { offset := 0x124, kind := .call26, target := .sym "__fcntl_dead_124" false, addend := 0 },
        { offset := 0x154, kind := .call26, target := .sym "__fcntl_dead_154" false, addend := 0 } ] := by
  dsimp only [fcntlMaskedAtom]
  rw [fcntlAtom_relocs_eq]
  decide

private theorem fcntl_veneers_mask {pl : LinkPlacement}
    (hven8c : pl.veneerAt fcntlAtom.id 0x8c = none)
    (hvenac : pl.veneerAt fcntlAtom.id 0xac = none) :
    fcntlCtx pl ⊢ AtomVeneersLoaded fcntlMaskedAtom (fcntlMaskPl pl) := by
  refine Entails.trans (affine_elim (fcntlCtx pl)) (atomVeneersLoaded_of_relocs fun r hr _ => ?_)
  rw [fcntlMaskedAtom_relocs_eq] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [fcntlMaskedAtom, fcntlMaskPl] using hven8c
  · simpa [fcntlMaskedAtom, fcntlMaskPl] using hvenac
  all_goals simp [fcntlMaskedAtom, fcntlMaskPl]

private theorem checkArm64AtomCall26_congr {a1 a2 : CodeAtom}
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc} {hints : Arm64AtomHints}
    {off : Nat} {st : Arm64StepState} {op : Op}
    (hBytes : a1.bytes = a2.bytes) (hRel : relocSiteAt a1.relocs off = relocSiteAt a2.relocs off) :
    checkArm64AtomCall26 a1 ccTable cc hints off st op = checkArm64AtomCall26 a2 ccTable cc hints off st op := by
  unfold checkArm64AtomCall26; rw [hBytes, hRel]

private theorem matchMuslLlscOr32LoopAt_congr {a1 a2 : CodeAtom} {off : Nat}
    (hBytes : a1.bytes = a2.bytes)
    (h0 : relocSiteAt a1.relocs off = relocSiteAt a2.relocs off)
    (h1 : relocSiteAt a1.relocs (off + 4) = relocSiteAt a2.relocs (off + 4))
    (h2 : relocSiteAt a1.relocs (off + 8) = relocSiteAt a2.relocs (off + 8))
    (h3 : relocSiteAt a1.relocs (off + 12) = relocSiteAt a2.relocs (off + 12)) :
    matchMuslLlscOr32LoopAt a1 off = matchMuslLlscOr32LoopAt a2 off := by
  unfold matchMuslLlscOr32LoopAt; rw [hBytes, h0, h1, h2, h3]

private theorem checkMuslAtomBlockInsns_congr {a1 a2 : CodeAtom}
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : MuslAtomHints) (mcfg0 : MachCFG Instr) (initFreeSlots : List Int) (term : Term)
    (hBytes : a1.bytes = a2.bytes) :
    ∀ (n curOff : Nat) (st : Arm64StepState) (freeSlots : List Int) (remOps : List Op),
      (∀ off, curOff ≤ off → off < curOff + 4 * n →
        relocSiteAt a1.relocs off = relocSiteAt a2.relocs off ∧
        (∀ r, relocSiteAt a1.relocs off = some r → r.kind = .call26)) →
      checkMuslAtomBlockInsns a1 ccTable cc hints mcfg0 initFreeSlots term n curOff st freeSlots remOps =
        checkMuslAtomBlockInsns a2 ccTable cc hints mcfg0 initFreeSlots term n curOff st freeSlots remOps
  | 0, _, _, _, _, _ => rfl
  | n + 1, curOff, st, freeSlots, remOps, hRange => by
      have hCur := hRange curOff (Nat.le_refl _) (by omega)
      unfold checkMuslAtomBlockInsns
      rw [← hCur.1]
      cases hRel : relocSiteAt a1.relocs curOff with
      | some r =>
          have hKind : r.kind = .call26 := hCur.2 r hRel
          simp only [hKind, beq_iff_eq, reduceCtorEq, ↓reduceIte, lo12RelocScale?, Option.isSome_none]
          cases remOps with
          | nil => rfl
          | cons op opsRest =>
              dsimp only
              rw [checkArm64AtomCall26_congr hBytes hCur.1]
              cases checkArm64AtomCall26 a2 ccTable cc hints.toArm64Hints curOff st op with
              | none => rfl
              | some st' =>
                  exact checkMuslAtomBlockInsns_congr ccTable cc hints mcfg0 initFreeSlots term
                    hBytes n (curOff + 4) st' freeSlots opsRest
                    (fun off hLo hHi => hRange off (by omega) (by omega))
      | none =>
          rw [hBytes]
          dsimp only
          split
          · rfl
          · cases _root_.Arm64.decode (word32OfBytesLE a2.bytes curOff) with
            | none => rfl
            | some insn =>
                dsimp only
                split; · rfl
                split; · rfl
                split; · rfl
                split; · rfl
                have hNoReloc : ∀ (m : Nat), m ≤ n →
                    (match checkMuslAtomNoRelocStep ccTable cc hints curOff insn st freeSlots remOps with
                     | some (st', fs', opsRest) =>
                         checkMuslAtomBlockInsns a1 ccTable cc hints mcfg0 initFreeSlots term m (curOff + 4) st' fs' opsRest
                     | none => false) =
                    (match checkMuslAtomNoRelocStep ccTable cc hints curOff insn st freeSlots remOps with
                     | some (st', fs', opsRest) =>
                         checkMuslAtomBlockInsns a2 ccTable cc hints mcfg0 initFreeSlots term m (curOff + 4) st' fs' opsRest
                     | none => false) := fun m hm => by
                  cases checkMuslAtomNoRelocStep ccTable cc hints curOff insn st freeSlots remOps with
                  | none => rfl
                  | some res =>
                      exact checkMuslAtomBlockInsns_congr ccTable cc hints mcfg0 initFreeSlots term
                        hBytes m (curOff + 4) res.1 res.2.1 res.2.2
                        (fun off hLo hHi => hRange off (by omega) (by omega))
                cases n with
                | zero => exact hNoReloc 0 (Nat.le_refl _)
                | succ n1 => cases n1 with
                  | zero => exact hNoReloc 1 (Nat.le_refl _)
                  | succ n2 => cases n2 with
                    | zero => exact hNoReloc 2 (Nat.le_refl _)
                    | succ n' =>
                        dsimp only
                        have hLlsc : checkMuslLlscOr32Loop a1 cc curOff st remOps =
                            checkMuslLlscOr32Loop a2 cc curOff st remOps := by
                          unfold checkMuslLlscOr32Loop
                          rw [matchMuslLlscOr32LoopAt_congr hBytes
                            (hRange curOff (by omega) (by omega)).1
                            (hRange (curOff + 4) (by omega) (by omega)).1
                            (hRange (curOff + 8) (by omega) (by omega)).1
                            (hRange (curOff + 12) (by omega) (by omega)).1]
                        rw [hLlsc]
                        split
                        · rename_i st' opsRest _
                          exact checkMuslAtomBlockInsns_congr ccTable cc hints mcfg0 initFreeSlots term
                            hBytes n' (curOff + 16) st' freeSlots opsRest
                            (fun off hLo hHi => hRange off (by omega) (by omega))
                        · exact hNoReloc (n' + 3) (Nat.le_refl _)

private theorem checkMuslAtomBlocksAux_congr {a1 a2 : CodeAtom}
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : MuslAtomHints) (mcfg0 : MachCFG Instr) (initFreeSlots : List Int)
    (hBytes : a1.bytes = a2.bytes) :
    ∀ (hs : List Arm64AtomBlockHint) (bs : List V4Block),
      (∀ h ∈ hs, h.dead = false →
        ∀ off, h.off ≤ off → off < h.off + 4 * h.insnsLen →
          relocSiteAt a1.relocs off = relocSiteAt a2.relocs off ∧
          (∀ r, relocSiteAt a1.relocs off = some r → r.kind = .call26)) →
      checkMuslAtomBlocksAux a1 ccTable cc hints mcfg0 initFreeSlots hs bs =
        checkMuslAtomBlocksAux a2 ccTable cc hints mcfg0 initFreeSlots hs bs
  | [], [], _ => rfl
  | h :: hs, b :: bs, hAll => by
      simp only [checkMuslAtomBlocksAux]
      have hBlk : checkMuslAtomBlock a1 ccTable cc hints mcfg0 initFreeSlots h b =
          checkMuslAtomBlock a2 ccTable cc hints mcfg0 initFreeSlots h b := by
        unfold checkMuslAtomBlock
        cases hd : h.dead with
        | true => simp only [↓reduceIte]
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact checkMuslAtomBlockInsns_congr ccTable cc hints mcfg0 initFreeSlots b.term hBytes
              h.insnsLen h.off _ h.freeSlots b.ops (hAll h (List.mem_cons_self ..) hd)
      rw [hBlk, checkMuslAtomBlocksAux_congr ccTable cc hints mcfg0 initFreeSlots hBytes hs bs
        (fun h' hm => hAll h' (List.mem_cons_of_mem _ hm))]
  | [], _ :: _, _ | _ :: _, [], _ => rfl

private theorem fcntl_live_relocs_eq (off : Nat) (hLive : off < 0xb8 ∨ 0x170 ≤ off) :
    relocSiteAt fcntlAtom.relocs off = relocSiteAt fcntlMaskedAtom.relocs off ∧
    (∀ r, relocSiteAt fcntlAtom.relocs off = some r → r.kind = .call26) := by
  have h1 : ∀ r ∈ fcntlAtom.relocs, r.offset = off → fcntlMaskReloc r = r ∧ r.kind = .call26 := by
    intro r hm hoff; rw [fcntlAtom_relocs_eq] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    all_goals (dsimp only at hoff; omega)
  rw [fcntlMaskedAtom, relocSiteAt_map_fcntlMask]
  cases h : relocSiteAt fcntlAtom.relocs off with
  | none => exact ⟨rfl, fun _ h' => by cases h'⟩
  | some r =>
      have ⟨hMem, hOff⟩ := relocSiteAt_some h
      have ⟨hm, hk⟩ := h1 r hMem hOff
      exact ⟨by simp [hm], fun r' h' => by cases h'; exact hk⟩

private theorem fcntl_hints_live_in_range :
    fcntl_hints.blocks.all (fun h => h.dead || decide (h.off + 4 * h.insnsLen ≤ 0xb8 ∨ 0x170 ≤ h.off)) = true := by
  decide

private theorem checkMuslAtom_congr {a1 a2 : CodeAtom}
    (ccTable : CallConvTable Arm64Loc) (hints : MuslAtomHints) (fn : V4Fn)
    (hAlign : a1.align = a2.align) (hBytes : a1.bytes = a2.bytes)
    (hAll : ∀ h ∈ hints.blocks, h.dead = false →
      ∀ off, h.off ≤ off → off < h.off + 4 * h.insnsLen →
        relocSiteAt a1.relocs off = relocSiteAt a2.relocs off ∧
        (∀ r, relocSiteAt a1.relocs off = some r → r.kind = .call26)) :
    checkMuslAtom a1 ccTable hints fn = checkMuslAtom a2 ccTable hints fn := by
  unfold checkMuslAtom
  rw [hAlign]
  cases hLk : ccTable.lookup fn.cc with
  | none => rfl
  | some cc =>
      dsimp only
      congr 1
      exact checkMuslAtomBlocksAux_congr ccTable cc hints _ _ hBytes hints.blocks fn.blocks hAll

private theorem fcntl_masked_cert1 :
    checkMuslAtom fcntlMaskedAtom muslCcTable fcntl_hints fcntl_l1 = true := by
  have hEq := checkMuslAtom_congr (a1 := fcntlAtom) (a2 := fcntlMaskedAtom)
    muslCcTable fcntl_hints fcntl_l1 rfl rfl fun h hm hd off hLo hHi => by
    have hBnd := List.all_eq_true.mp fcntl_hints_live_in_range h hm
    simp only [hd, Bool.false_or, decide_eq_true_eq] at hBnd
    exact fcntl_live_relocs_eq off (by omega)
  rw [← hEq]
  exact fcntl_cert1

private abbrev FcntlSvcStep (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (spec : V4CallSpec SepProp) : Prop :=
  ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64),
    pc0.toNat % 4 = 0 →
    Reaches onExit pc0
      (fcntlCtx pl ∗ codeAt pc0 (leBytes32 svc0InstrWord) ∗
        regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
        spec.pre ([Arm64Loc.gpr 8, Arm64Loc.gpr 0, Arm64Loc.gpr 1, Arm64Loc.gpr 2].map
          (Arm64Loc.readMachineRegs rb)))
      (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
        ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
          spec.post ([Arm64Loc.gpr 8, Arm64Loc.gpr 0, Arm64Loc.gpr 1, Arm64Loc.gpr 2].map
            (Arm64Loc.readMachineRegs rb)) [.int .w64 r])

private theorem fcntl_lower_l2 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (envCtx : Arm64EnvCtx) (hpl : FcntlPlacement pl)
    (hCallRet : ∀ sig spec,
      callConvToCallSig? cc1_1 32 .sysv = some sig →
      envCtx.calls 0 3 spec →
      fcntlCtx pl ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret") (V4CallSpec.toCallSpec sig spec))
    (hSvc1 : ∀ spec, envCtx.calls 1 9 spec → FcntlSvcStep onExit pl spec)
    (hSvc2 : ∀ spec, envCtx.calls 2 9 spec → FcntlSvcStep onExit pl spec)
    (hSvc3 : ∀ spec, envCtx.calls 3 9 spec → FcntlSvcStep onExit pl spec) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr fcntlAtom.id) (fcntlCtx pl) envCtx
      cc3_1 112 .sysv
      (MuslFrameChunksAbLayout fcntl_hints.frameSize 112 fcntl_hints.chunks) fcntl_l2 := by
  rcases hpl with ⟨_, _, hven8c, hvenac⟩
  have hCodeM : fcntlCtx pl ⊢ CodeAtomLoaded fcntlMaskedAtom (fcntlMaskPl pl) :=
    Entails.trans (sepConj_elim_left _ _) (fcntl_codeAtom_mask pl)
  have hL1 := muslAtomBridge_abiLowerSoundTermTpidrWith onExit fcntlMaskedAtom (fcntlMaskPl pl)
    (fcntlCtx pl) muslCcTable cc3_1 fcntl_hints fcntl_l1 envCtx 32 (fun _ => 32)
    rfl (fun _ h => h) hCodeM (fcntl_veneers_mask hven8c hvenac) fcntl_masked_cert1
    (by intro d hd; simp only [fcntl_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd; decide)
    (by intro desc calleeCc sig spec hMem hCc hSig hCall
        simp only [fcntl_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        subst hMem
        have hCcEq : calleeCc = cc1_1 := by
          have hLk : muslCcTable.lookup 3 = some cc1_1 := rfl
          rw [hLk] at hCc; exact Option.some.inj hCc.symm
        subst hCcEq
        exact ⟨by simp [LinkPlacement.isUndefWeakTarget],
          by simpa [LinkPlacement.resolveTarget, fcntlMaskPl] using hCallRet sig spec hSig hCall⟩)
    (hStackBound := by decide)
    (hSvcCalls := by
      intro desc spec hMem _ hCall pc0 rb tp0 hAl
      simp only [fcntl_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · exact hSvc1 spec hCall pc0 rb tp0 hAl
      · exact hSvc2 spec hCall pc0 rb tp0 hAl
      · exact hSvc3 spec hCall pc0 rb tp0 hAl)
    (hSvcExiting := by
      intro desc _ hMem hEx
      simp only [fcntl_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl <;> simp at hEx)
  exact Arm64AbiLowerSoundTermTpidrWith.of_refines (hAlloc := by decide) (hCtx := Entails.rfl)
    (hRef := L2.checkRaise_sound_term arm64V4Arch .erased (fcntlCtx pl) (instSepPersistentFcntlCtx pl)
      fcntl_l1 fcntl_l2 L2.L2Hints.default
      (by intro _ _ h; cases h) (by intro _ _ h; cases h) fcntl_cert2)
    (hLower := hL1)

/-! ## 3. Shared Pure Bitvector & Call Helpers -/

private theorem call_erased_ret64 {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {P F : SepProp}
    {spec : V4CallSpec SepProp} {argVals : List Val}
    (hCall : envCtx.calls sym cc spec)
    (hArgs : envGetList env argVars = argVals := by rfl)
    (hPre : P ⊢ (spec.pre argVals ∗ F))
    (hPostOther : ∀ rets : List Val, (∀ r : BitVec 64, rets ≠ [.int .w64 r]) →
      spec.post argVals rets ⊢ ⌜False⌝)
    (hCont : ∀ r : BitVec 64, (spec.post argVals [.int .w64 r] ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o) rest (.int .w64 r :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab (fun o _ => onExit o)
      (.call sym cc argVars :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule arm64V4Arch envCtx cfg ab
    (fun o _ => onExit o) (F := F) (spec := spec) hCall ?_ ?_
  · rw [hArgs]; exact hPre
  · intro rets
    rw [hArgs]
    by_cases h1 : ∃ r : BitVec 64, rets = [.int .w64 r]
    · rcases h1 with ⟨r, rfl⟩
      exact hCont r
    · have hOther : ∀ r : BitVec 64, rets ≠ [.int .w64 r] := fun r h => h1 ⟨r, h⟩
      exact Entails.trans (sepConj_mono_left _ (hPostOther rets hOther))
        (pure_sepConj_elim_left False.elim)

private def syscallRetOkV4Spec : V4CallSpec SepProp where
  cc := 3
  pre := fun args => match args with | [.int .w64 r] => ⌜r < syscallErrThreshold⌝ | _ => ⌜False⌝
  post := fun args rets => match args, rets with | [.int .w64 r], [.int .w64 ret] => ⌜ret = r⌝ | _, _ => ⌜False⌝

private theorem fcntl_ret_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sig : CallSig} (hpl : FcntlPlacement pl)
    (hSig : callConvToCallSig? cc1_1 32 .sysv = some sig) :
    fcntlCtx pl ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret")
      (V4CallSpec.toCallSpec sig syscallRetOkV4Spec) :=
  abiCallOk_seam_fnSpecAt hSig (Nat.le_refl 32)
    (fun _ => by dsimp only [syscallRetOkV4Spec, syscallRetOkSpec, readCallConvArgs, cc1_1, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.rfl)
    (fun _ _ => by dsimp only [syscallRetOkV4Spec, syscallRetOkSpec, readCallConvArgs, readCallConvRets, cc1_1, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.rfl)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (syscall_ret_sym_fast_ok hpl.2.1))

private theorem fcntl_ret_other (rArg : BitVec 64) (rets : List Val)
    (hne : ∀ r : BitVec 64, rets ≠ [.int .w64 r]) :
    syscallRetOkV4Spec.post [.int .w64 rArg] rets ⊢ ⌜False⌝ := by
  dsimp only [syscallRetOkV4Spec]; split
  · exact False.elim (hne _ rfl)
  · exact Entails.rfl

private abbrev fcntlStackFrame (ab : AllocaId → BitVec 64) (a2 : BitVec 64) : SepProp :=
  ptsTo (ab 0 + 40#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 a2)) ∗
  ptsTo (ab 0 + 24#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 4294967288#64)) ∗
  ptsTo (ab 0 + 16#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (ab 0 + 32#64))) ∗
  ptsTo (ab 0 + 8#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (ab 0 + 48#64))) ∗
  ptsTo (ab 0) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (ab 0 + 48#64))) ∗
  ⌜(ab 0).toNat + { size := 48 : AllocaSlot }.size ≤ 2 ^ 64⌝ ∗
  ptsToUninit (ab 0 + 32#64) 8 ∗ emp

private theorem trunc32_sxtw64_eq (x : BitVec 64) :
    ((x <<< (32 : Nat)).sshiftRight 32).truncate 32 = x.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft]
  simp [hi, show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega,
    show 32 + i - 32 = i by omega, show ¬ (64 ≤ i) by omega]

private theorem trunc32_sxtw_eq (x : BitVec 64) :
    (((x.truncate 32).zeroExtend 64 <<< (32 : Nat)).sshiftRight 32).truncate 32 = x.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft]
  simp [hi, show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega,
    show 32 + i - 32 = i by omega, show ¬ (64 ≤ i) by omega]; omega

private theorem lt_2_31_lt_errThreshold {v : BitVec 64} (h : v.toNat < 2 ^ 31) :
    v < syscallErrThreshold := by
  rw [BitVec.lt_def]
  change v.toNat < (0xfffffffffffff001#64).toNat
  have : (0xfffffffffffff001#64).toNat = 2 ^ 64 - 4095 := by decide
  omega

private theorem sxtw_of_lt_2_31 {v : BitVec 64} (h : v.toNat < 2 ^ 31) :
    (v <<< (32 : Nat)).sshiftRight 32 = v := by
  apply BitVec.eq_of_toInt_eq
  have h1 : (v <<< (32 : Nat)).toNat = v.toNat * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have h2 : (v <<< (32 : Nat)).toInt = ((v.toNat * 2 ^ 32 : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, h1]; split <;> omega
  have h3 : v.toInt = (v.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  rw [BitVec.toInt_sshiftRight, h2, h3,
    show (((v.toNat * 2 ^ 32 : Nat) : Int) >>> (32 : Nat)) =
      (((v.toNat * 2 ^ 32 : Nat) : Int) / ((2 ^ 32 : Nat) : Int)) by simp [Int.shiftRight_eq_div_pow]]
  omega

private theorem fdStatusFlags_lt_errThreshold (desc : FdEntry) :
    AsmCore.fdStatusFlags arm64Abi desc < syscallErrThreshold := by
  rcases desc with ⟨_, acc, app, _, nb, _, k, _⟩
  unfold AsmCore.fdStatusFlags
  cases k <;> cases acc <;> cases app <;> cases nb <;>
    (simp only [Bool.false_eq_true, ↓reduceIte]; decide)

private theorem dupfd_cmn22_ne {v : BitVec 64} (hLt : v.toNat < FsState.maxOpenFds) :
    (BitVec.truncate 32 v + 22#32 == 0#32) = false := by
  have hMax : FsState.maxOpenFds = 1024 := rfl
  rw [beq_eq_false_iff_ne]
  intro hEq
  have hNat := congrArg BitVec.toNat hEq
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 32)] at hNat
  omega

private theorem dupfd_sign_zero {v : BitVec 64} (hLt : v.toNat < FsState.maxOpenFds) :
    (v &&& 0x80000000#64 != 0#64) = false := by
  have hMax : FsState.maxOpenFds = 1024 := rfl
  rw [bne_eq_false_iff_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  by_cases h31 : i = 31
  · subst h31
    have hZero : v.getLsbD 31 = false := by
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
      exact Nat.testBit_lt_two_pow (by omega)
    rw [hZero]; rfl
  · have hMask : (0x80000000#64).getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat,
        show (0x80000000#64).toNat = 2 ^ 31 by decide, Nat.testBit_two_pow]
      simp [Ne.symm h31]
    rw [hMask]; simp

private theorem fcntl_svc_step_lift {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc0 tp0 : BitVec 64} {rb : MachineRegs}
    {P : Prop} {preR : SepProp} {postPred : BitVec 64 → Prop} {postR : BitVec 64 → SepProp}
    (hStep : P → Reaches onExit pc0
      (codeAt pc0 (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ preR))
      (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗
        ∃ₛ r : BitVec 64, ⌜postPred r⌝ ∗ regsOwn { rb with x0 := r } ∗ postR r)) :
    Reaches onExit pc0
      (fcntlCtx pl ∗ codeAt pc0 (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
        (⌜P⌝ ∗ preR))
      (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
        ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗ (⌜postPred r⌝ ∗ postR r)) := by
  refine Reaches.mono_pre
    (P' := ⌜P⌝ ∗ ((codeAt pc0 (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ preR)) ∗
      (fcntlCtx pl ∗ tpidrOwn .discarded tp0)))
    (by sep_perm) (Reaches.pure_left fun hp => ?_)
  refine Reaches.conseq (Entails.refl _) (fun _ => ?_)
    (Reaches.frame (R := fcntlCtx pl ∗ tpidrOwn .discarded tp0) (hStep hp))
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
  rw [sepExists_sepConj_left]; refine sepExists_elim fun r => ?_
  refine Entails.trans
    (Q := tpidrOwn .discarded tp0 ∗ (regsOwn { rb with x0 := r } ∗ (⌜postPred r⌝ ∗ postR r)))
    (by sep_perm) (sepConj_mono_right _ ?_)
  exact sepExists_intro (fun r => regsOwn { rb with x0 := r } ∗ ⌜postPred r⌝ ∗ postR r) r

/-! ## 4. Generic V5 Cores (`0xa8 -> 0xac` and `0x64 + 0x84 -> 0x8c`) -/

/-- Generic ProofLib V5 helper for musl `fcntl(fd, cmd, arg)` commands taking the direct
    `SVC #0` (`0xa8`) -> `__syscall_ret` (`0xac`) path (`F_GETFD`, `F_SETFD`, `F_GETFL`). -/
private theorem fcntl_generic_a8_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (cmd32 : BitVec 32)
    (preFull : MachineRegs → Prop)
    (preProp : BitVec 32 → BitVec 64 → Prop)
    (hPreFull : ∀ rb, preFull rb → preProp (rb.x0.truncate 32) rb.x2 ∧ rb.x1.truncate 32 = cmd32)
    (preRes : SepProp) [SepNoTpidr preRes]
    (postFn : BitVec 32 → BitVec 64 → BitVec 64 → SepProp)
    [∀ fd32 a2 r, SepNoTpidr (postFn fd32 a2 r)]
    (hpl : FcntlPlacement pl)
    (hSvc : ∀ (pc0 : BitVec 64) (rb : MachineRegs),
      pc0.toNat % 4 = 0 →
      rb.x8 = SYS_FCNTL →
      rb.x1.truncate 32 = cmd32 →
      preProp (rb.x0.truncate 32) rb.x2 →
      Reaches onExit pc0
        (codeAt pc0 (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ preRes))
        (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗
          ∃ₛ retVal : BitVec 64, ⌜retVal < syscallErrThreshold⌝ ∗
            regsOwn { rb with x0 := retVal } ∗ postFn (rb.x0.truncate 32) rb.x2 retVal))
    (hCmdNe4 : (cmd32 == 4#32) = false := by decide)
    (hCmdNe7 : (cmd32 == 7#32) = false := by decide)
    (hCmdNe9 : (cmd32 == 9#32) = false := by decide)
    (hCmdNeDup : (cmd32 == 0x406#32) = false := by decide) :
    AbiCallOk onExit (pl.symAddr "fcntl") (fcntlCtx pl)
      { stackNeed := 112
        pre := fun rb => ⌜preFull rb⌝ ∗ preRes
        post := fun rb rb' =>
          postFn (rb.x0.truncate 32) rb.x2 rb'.x0 } := by
  let svcA8V4 : V4CallSpec SepProp :=
    { cc := 9
      pre := fun args => match args with
        | [.int .w64 nr, .int .w64 fdArg, .int .w64 cmdArg, .int .w64 arg] =>
            ⌜nr = SYS_FCNTL ∧ cmdArg.truncate 32 = cmd32 ∧ preProp (fdArg.truncate 32) arg⌝ ∗ preRes
        | _ => ⌜False⌝
      post := fun args rets => match args, rets with
        | [_, .int .w64 fdArg, _, .int .w64 arg], [.int .w64 r] =>
            ⌜r < syscallErrThreshold⌝ ∗ postFn (fdArg.truncate 32) arg r
        | _, _ => ⌜False⌝ }
  let v4Spec : V4CallSpec SepProp :=
    { cc := 7
      pre := fun args => match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2] =>
            ⌜preProp (a0.truncate 32) a2 ∧ a1.truncate 32 = cmd32⌝ ∗ preRes
        | _ => ⌜False⌝
      post := fun args rets => match args, rets with
        | [.int .w64 a0, _, .int .w64 a2], [.int .w64 r] =>
            postFn (a0.truncate 32) a2 r
        | _, _ => ⌜False⌝ }
  haveI : ∀ args, SepNoTpidr (v4Spec.pre args) := fun args => by
    dsimp only [v4Spec]; split <;> exact inferInstance
  haveI : ∀ args rets, SepNoTpidr (v4Spec.post args rets) := fun args rets => by
    dsimp only [v4Spec]; split <;> exact inferInstance
  let envCtx : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty (fun _ => 0#64) muslCcTable).withCall 0 3 syscallRetOkV4Spec).withCall 3 9 svcA8V4
  have hLower := fcntl_lower_l2 onExit pl envCtx hpl
    (fun sig spec hSig hCall => by
      rcases hCall with ⟨hEq, _, _⟩ | ⟨_, _, rfl⟩ | hEmpty
      · cases hEq
      · exact fcntl_ret_fnSpecAt hpl hSig
      · cases hEmpty)
    (fun _ hCall _ _ _ _ => by rcases hCall with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ | hEmpty <;> first | cases hEq | cases hEmpty)
    (fun _ hCall _ _ _ _ => by rcases hCall with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ | hEmpty <;> first | cases hEq | cases hEmpty)
    (fun spec hCall pc0 rb tp0 hAl => by
      rcases hCall with ⟨_, _, rfl⟩ | ⟨hEq, _, _⟩ | hEmpty
      · dsimp only [svcA8V4, List.map, Arm64Loc.readMachineRegs]
        have hG0 : rb.readGpr 0#5 = rb.x0 := rfl; have hG1 : rb.readGpr 1#5 = rb.x1 := rfl
        have hG2 : rb.readGpr 2#5 = rb.x2 := rfl; have hG8 : rb.readGpr 8#5 = rb.x8 := rfl
        rw [hG0, hG1, hG2, hG8]
        exact fcntl_svc_step_lift fun ⟨hnr, hcmd, hpre⟩ => hSvc pc0 rb hAl hnr hcmd hpre
      · cases hEq
      · cases hEmpty)
  have hOk := abiCallOk_of_abiLowerSoundTermTpidrWith hLower (spec := v4Spec) ?_
  · rw [hpl.1]
    exact AbiCallOk.conseq (Nat.le_refl 112)
      (fun rb => by
        dsimp only [V4CallSpec.toAbiSpec, v4Spec, readCallConvArgs, cc3_1, aapcs64CallConv, Arm64Loc.readMachineRegs]
        exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left (hPreFull rb h) Entails.rfl)
      (fun _ _ => by dsimp only [V4CallSpec.toAbiSpec, v4Spec, readCallConvArgs, readCallConvRets, cc3_1, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.rfl) hOk
  · intro tp args ab _
    dsimp only [v4Spec]; split
    · rename_i a0 a1 a2; rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hPre, hCmdEq⟩ => ?_
      prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8]; prog_enter; prog_steps
      prog_branch_false by rw [hCmdEq]; exact hCmdNe4
      prog_steps
      prog_branch_false by rw [hCmdEq]; exact hCmdNe7
      prog_steps
      prog_branch_false by rw [hCmdEq]; exact hCmdNe9
      prog_steps
      prog_branch_true by rw [hCmdEq]; simp [bne, hCmdNeDup]
      prog_steps
      refine call_erased_ret64 (spec := svcA8V4) (F := fcntlStackFrame ab a2)
        (argVals := [.int .w64 25#64, .int .w64 ((a0 <<< (32 : Nat)).sshiftRight 32),
          .int .w64 ((BitVec.zeroExtend 64 (BitVec.truncate 32 a1) <<< (32 : Nat)).sshiftRight 32), .int .w64 a2])
        (Or.inl ⟨rfl, rfl, rfl⟩) (by simp [envGetList, envGet]) ?_
        (fun rets hne => by dsimp only [svcA8V4]; split <;> first | exact False.elim (hne _ rfl) | exact Entails.rfl) ?_
      · dsimp only [svcA8V4, fcntlStackFrame]
        have hCmdArg : (((BitVec.zeroExtend 64 (BitVec.truncate 32 a1) <<< (32 : Nat)).sshiftRight 32).truncate 32) = cmd32 := by
          rw [trunc32_sxtw_eq, hCmdEq]
        have hPreArg : preProp (((a0 <<< (32 : Nat)).sshiftRight 32).truncate 32) a2 := by
          rw [trunc32_sxtw64_eq]; exact hPre
        exact Entails.trans (by sep_perm)
          (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hCmdArg, hPreArg⟩ Entails.rfl))
      · intro rv; dsimp only [svcA8V4]; rw [trunc32_sxtw64_eq, sepConj_assoc]
        refine pure_sepConj_elim_left fun hLt => ?_
        refine call_erased_ret64 (spec := syscallRetOkV4Spec) (argVals := [.int .w64 rv])
          (F := postFn (a0.truncate 32) a2 rv ∗ fcntlStackFrame ab a2)
          (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by simp [envGetList, envGet])
          (pure_sepConj_intro_left hLt Entails.rfl) (fcntl_ret_other rv) ?_
        intro rv2; dsimp only [syscallRetOkV4Spec]; refine pure_sepConj_elim_left fun hRv2 => ?_
        subst hRv2; prog_steps; dsimp only [fcntlStackFrame]; prog_reclaim; sep_perm
    · exact pure_sepConj_elim_left False.elim

/-- Generic ProofLib V5 helper for musl `fcntl(fd, F_DUPFD_CLOEXEC, arg)` taking the two-syscall
    `SVC #0` (`0x64` `F_DUPFD_CLOEXEC`) + `SVC #0` (`0x84` `F_SETFD`) -> `__syscall_ret` (`0x8c`) path. -/
private theorem fcntl_dupfd_cloexec_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (preProp : BitVec 32 → BitVec 64 → Prop)
    (preRes : SepProp) [SepNoTpidr preRes]
    (midRes : BitVec 32 → BitVec 64 → BitVec 64 → SepProp)
    (postRes : BitVec 32 → BitVec 64 → BitVec 64 → SepProp)
    [∀ fd32 a2 r, SepNoTpidr (postRes fd32 a2 r)]
    (hpl : FcntlPlacement pl)
    (hSvc1 : ∀ (pc0 : BitVec 64) (rb : MachineRegs),
      pc0.toNat % 4 = 0 →
      rb.x8 = SYS_FCNTL →
      rb.x1 = 0x406#64 →
      preProp (rb.x0.truncate 32) rb.x2 →
      Reaches onExit pc0
        (codeAt pc0 (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ preRes))
        (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗
          ∃ₛ newFd : BitVec 64, ⌜newFd.toNat < FsState.maxOpenFds⌝ ∗
            regsOwn { rb with x0 := newFd } ∗ midRes (rb.x0.truncate 32) rb.x2 newFd))
    (hSvc2 : ∀ (fd0 : BitVec 32) (arg0 newFd : BitVec 64) (pc0 : BitVec 64) (rb : MachineRegs),
      pc0.toNat % 4 = 0 →
      rb.x8 = SYS_FCNTL →
      rb.x0 = newFd →
      newFd.toNat < FsState.maxOpenFds →
      rb.x1 = 2#64 →
      rb.x2 = 1#64 →
      Reaches onExit pc0
        (codeAt pc0 (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ midRes fd0 arg0 newFd))
        (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗
          regsOwn { rb with x0 := 0#64 } ∗ postRes fd0 arg0 newFd)) :
    AbiCallOk onExit (pl.symAddr "fcntl") (fcntlCtx pl)
      { stackNeed := 112
        pre := fun rb =>
          ⌜preProp (rb.x0.truncate 32) rb.x2 ∧ rb.x1.truncate 32 = AsmCore.F_DUPFD_CLOEXEC_W32⌝ ∗ preRes
        post := fun rb rb' =>
          postRes (rb.x0.truncate 32) rb.x2 rb'.x0 } := by
  let svc1V4 : V4CallSpec SepProp :=
    { cc := 9
      pre := fun args => match args with
        | [.int .w64 nr, .int .w64 fdArg, .int .w64 cmdArg, .int .w64 arg] =>
            ⌜nr = SYS_FCNTL ∧ cmdArg = 0x406#64 ∧ preProp (fdArg.truncate 32) arg⌝ ∗ preRes
        | _ => ⌜False⌝
      post := fun args rets => match args, rets with
        | [_, .int .w64 fdArg, _, .int .w64 arg], [.int .w64 r] =>
            ⌜r.toNat < FsState.maxOpenFds⌝ ∗ midRes (fdArg.truncate 32) arg r
        | _, _ => ⌜False⌝ }
  let svc2For (fd0 : BitVec 32) (arg0 : BitVec 64) : V4CallSpec SepProp :=
    { cc := 9
      pre := fun args => match args with
        | [.int .w64 nr, .int .w64 newFd, .int .w64 cmdArg, .int .w64 arg] =>
            ⌜nr = SYS_FCNTL ∧ newFd.toNat < FsState.maxOpenFds ∧ cmdArg = 2#64 ∧ arg = 1#64⌝ ∗
            midRes fd0 arg0 newFd
        | _ => ⌜False⌝
      post := fun args rets => match args, rets with
        | [_, .int .w64 newFd, _, _], [.int .w64 r] =>
            ⌜r = 0#64⌝ ∗ postRes fd0 arg0 newFd
        | _, _ => ⌜False⌝ }
  let v4Spec : V4CallSpec SepProp :=
    { cc := 7
      pre := fun args => match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2] =>
            ⌜preProp (a0.truncate 32) a2 ∧ a1.truncate 32 = AsmCore.F_DUPFD_CLOEXEC_W32⌝ ∗ preRes
        | _ => ⌜False⌝
      post := fun args rets => match args, rets with
        | [.int .w64 a0, _, .int .w64 a2], [.int .w64 r] =>
            postRes (a0.truncate 32) a2 r
        | _, _ => ⌜False⌝ }
  haveI : ∀ args, SepNoTpidr (v4Spec.pre args) := fun args => by
    dsimp only [v4Spec]; split <;> exact inferInstance
  haveI : ∀ args rets, SepNoTpidr (v4Spec.post args rets) := fun args rets => by
    dsimp only [v4Spec]; split <;> exact inferInstance
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun s c sp =>
        (s = 0 ∧ c = 3 ∧ sp = syscallRetOkV4Spec) ∨
        (s = 1 ∧ c = 9 ∧ sp = svc1V4) ∨
        (s = 2 ∧ c = 9 ∧ ∃ fd0 arg0, sp = svc2For fd0 arg0)
      callsInd := fun _ _ _ => False
      callConvs := muslCcTable }
  have hLower := fcntl_lower_l2 onExit pl envCtx hpl
    (fun sig spec hSig hCall => by
      rcases hCall with ⟨_, _, rfl⟩ | ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩
      · exact fcntl_ret_fnSpecAt hpl hSig
      · cases hEq
      · cases hEq)
    (fun spec hCall pc0 rb tp0 hAl => by
      rcases hCall with ⟨hEq, _, _⟩ | ⟨_, _, rfl⟩ | ⟨hEq, _, _⟩
      · cases hEq
      · dsimp only [svc1V4, List.map, Arm64Loc.readMachineRegs]
        have hG0 : rb.readGpr 0#5 = rb.x0 := rfl; have hG1 : rb.readGpr 1#5 = rb.x1 := rfl
        have hG2 : rb.readGpr 2#5 = rb.x2 := rfl; have hG8 : rb.readGpr 8#5 = rb.x8 := rfl
        rw [hG0, hG1, hG2, hG8]
        exact fcntl_svc_step_lift fun ⟨hnr, hcmd, hpre⟩ => hSvc1 pc0 rb hAl hnr hcmd hpre
      · cases hEq)
    (fun spec hCall pc0 rb tp0 hAl => by
      rcases hCall with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ | ⟨_, _, fd0, arg0, rfl⟩
      · cases hEq
      · cases hEq
      · dsimp only [svc2For, List.map, Arm64Loc.readMachineRegs]
        have hG0 : rb.readGpr 0#5 = rb.x0 := rfl; have hG1 : rb.readGpr 1#5 = rb.x1 := rfl
        have hG2 : rb.readGpr 2#5 = rb.x2 := rfl; have hG8 : rb.readGpr 8#5 = rb.x8 := rfl
        rw [hG0, hG1, hG2, hG8]
        exact fcntl_svc_step_lift fun ⟨hnr, hlt, hcmd, harg⟩ =>
          Reaches.conseq (Entails.refl _) (fun _ =>
            sepConj_mono_right _ (Entails.trans (pure_sepConj_intro_left rfl Entails.rfl)
              (sepExists_intro (fun r => ⌜r = 0#64⌝ ∗ regsOwn { rb with x0 := r } ∗ postRes fd0 arg0 rb.x0) 0#64)))
            (hSvc2 fd0 arg0 rb.x0 pc0 rb hAl hnr rfl hlt hcmd harg))
    (fun _ hCall _ _ _ _ => by rcases hCall with ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ | ⟨hEq, _, _⟩ <;> cases hEq)
  have hOk := abiCallOk_of_abiLowerSoundTermTpidrWith hLower (spec := v4Spec) ?_
  · rw [hpl.1]
    exact AbiCallOk.conseq (Nat.le_refl 112)
      (fun _ => by dsimp only [V4CallSpec.toAbiSpec, v4Spec, readCallConvArgs, cc3_1, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.rfl)
      (fun _ _ => by dsimp only [V4CallSpec.toAbiSpec, v4Spec, readCallConvArgs, readCallConvRets, cc3_1, aapcs64CallConv, Arm64Loc.readMachineRegs]; exact Entails.rfl) hOk
  · intro tp args ab _
    dsimp only [v4Spec]; split
    · rename_i a0 a1 a2; rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hPre, hCmdEq⟩ => ?_
      prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8]; prog_enter; prog_steps
      prog_branch_false by rw [hCmdEq]; decide
      prog_steps
      prog_branch_false by rw [hCmdEq]; decide
      prog_steps
      prog_branch_false by rw [hCmdEq]; decide
      prog_steps
      prog_branch_false by rw [hCmdEq]; decide
      prog_steps
      refine call_erased_ret64 (spec := svc1V4) (F := fcntlStackFrame ab a2)
        (argVals := [.int .w64 25#64, .int .w64 ((a0 <<< (32 : Nat)).sshiftRight 32),
          .int .w64 1030#64, .int .w64 a2])
        (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by simp [envGetList, envGet]) ?_
        (fun rets hne => by dsimp only [svc1V4]; split <;> first | exact False.elim (hne _ rfl) | exact Entails.rfl) ?_
      · dsimp only [svc1V4, fcntlStackFrame]
        have hPreArg : preProp (((a0 <<< (32 : Nat)).sshiftRight 32).truncate 32) a2 := by
          rw [trunc32_sxtw64_eq]; exact hPre
        exact Entails.trans (by sep_perm)
          (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hPreArg⟩ Entails.rfl))
      · intro newFd; dsimp only [svc1V4]; rw [trunc32_sxtw64_eq, sepConj_assoc]
        refine pure_sepConj_elim_left fun hFdLt => ?_
        have hMax : FsState.maxOpenFds = 1024 := rfl
        have hSxtwFd : (newFd <<< (32 : Nat)).sshiftRight 32 = newFd := sxtw_of_lt_2_31 (by omega)
        prog_steps
        prog_branch_false by exact dupfd_cmn22_ne hFdLt
        prog_steps
        prog_branch_false by exact dupfd_sign_zero hFdLt
        prog_steps
        refine call_erased_ret64 (spec := svc2For (a0.truncate 32) a2) (F := fcntlStackFrame ab a2)
          (argVals := [.int .w64 25#64, .int .w64 ((newFd <<< (32 : Nat)).sshiftRight 32),
            .int .w64 2#64, .int .w64 1#64])
          (Or.inr (Or.inr ⟨rfl, rfl, a0.truncate 32, a2, rfl⟩)) (by simp [envGetList, envGet]) ?_
          (fun rets hne => by dsimp only [svc2For]; split <;> first | exact False.elim (hne _ rfl) | exact Entails.rfl) ?_
        · dsimp only [svc2For]; rw [hSxtwFd]
          exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hFdLt, rfl, rfl⟩ Entails.rfl)
        · intro _; dsimp only [svc2For]; rw [hSxtwFd, sepConj_assoc]
          refine pure_sepConj_elim_left fun _ => ?_; prog_steps
          refine call_erased_ret64 (spec := syscallRetOkV4Spec) (argVals := [.int .w64 newFd])
            (F := postRes (a0.truncate 32) a2 newFd ∗ fcntlStackFrame ab a2)
            (Or.inl ⟨rfl, rfl, rfl⟩) (by simp [envGetList, envGet])
            (pure_sepConj_intro_left (lt_2_31_lt_errThreshold (by omega)) Entails.rfl)
            (fcntl_ret_other newFd) ?_
          intro rv2; dsimp only [syscallRetOkV4Spec]; refine pure_sepConj_elim_left fun hRv2 => ?_
          subst hRv2; prog_steps; dsimp only [fcntlStackFrame]; prog_reclaim; sep_perm
    · exact pure_sepConj_elim_left False.elim

private theorem fcntl_svc_det {onExit : ProcessOutcome → Prop} {pc0 v : BitVec 64}
    {rb : MachineRegs} {P Q : SepProp}
    (hLt : v < syscallErrThreshold)
    (hStep : Reaches onExit pc0 P
      (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ regsOwn { rb with x0 := v } ∗ Q)) :
    Reaches onExit pc0 P
      (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗
        ∃ₛ retVal : BitVec 64, ⌜retVal < syscallErrThreshold⌝ ∗
          regsOwn { rb with x0 := retVal } ∗ (⌜retVal = v⌝ ∗ Q)) := by
  refine Reaches.conseq (Entails.refl _) (fun _ => ?_) hStep
  refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ v))
  exact pure_sepConj_intro_left hLt (sepConj_mono_right _ (pure_sepConj_intro_left rfl Entails.rfl))

private theorem fcntl_svc_getfl_stdio {onExit : ProcessOutcome → Prop} {pc0 : BitVec 64}
    {rb : MachineRegs} {P Q : SepProp}
    (hStep : Reaches onExit pc0 P
      (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗
        ∃ₛ ret : BitVec 64, ⌜ret.toNat < 2 ^ 31 ∧ (ret.truncate 32).msb = false⌝ ∗
          regsOwn { rb with x0 := ret } ∗ Q)) :
    Reaches onExit pc0 P
      (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗
        ∃ₛ retVal : BitVec 64, ⌜retVal < syscallErrThreshold⌝ ∗
          regsOwn { rb with x0 := retVal } ∗
            (⌜retVal.toNat < 2 ^ 31 ∧ (retVal.truncate 32).msb = false⌝ ∗ Q)) := by
  refine Reaches.conseq (Entails.refl _) (fun _ => ?_) hStep
  refine sepConj_mono_right _ (sepExists_elim fun ret => pure_sepConj_elim_left fun ⟨hLt, hMsb⟩ => ?_)
  refine Entails.trans ?_ (sepExists_intro _ ret)
  exact pure_sepConj_intro_left (lt_2_31_lt_errThreshold hLt)
    (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hLt, hMsb⟩ Entails.rfl))

/-! ## 5. Exported Concrete `fcntl` Theorems (All 8 Instances) -/

public section

/-- `fcntl(0, F_DUPFD_CLOEXEC, 3)` duplicating interactive `stdin` to a fresh `.stdio` fd `≥ 3`
    with `cloexec = true`. -/
theorem fcntl_dupfd_cloexec_stdin_from3_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (hpl : FcntlPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "fcntl") (fcntlCtx pl)
      { stackNeed := 112
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = 0#32 ∧ rb.x1.truncate 32 = AsmCore.F_DUPFD_CLOEXEC_W32 ∧
            rb.x2 = 3#64 ∧ (closed &&& 1#3) = 0#3⌝ ∗
          (fdCredit 1 ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes)
        post := fun _ rb' =>
          ∃ₛ newFd : BitVec 64, ∃ₛ off0 : Nat,
            ⌜3 ≤ newFd.toNat ∧ newFd.toNat < FsState.maxOpenFds ∧
              off0 ≤ allBytes.elim pos List.length ∧ rb'.x0 = newFd⌝ ∗
            fdOwn newFd .full
              { accMode := .rdonly, append := false,
                cloexec := true, offset := off0, kind := .stdio } ∗
            stdinInteractive pos avail queue kIn kOut kErr closed allBytes } := by
  let descOf (off0 : Nat) : FdEntry :=
    { accMode := .rdonly, append := false, cloexec := true, offset := off0, kind := .stdio }
  let stdinR : SepProp := stdinInteractive pos avail queue kIn kOut kErr closed allBytes
  let fdRes (newFd : BitVec 64) : SepProp :=
    ∃ₛ off0 : Nat,
      ⌜3 ≤ newFd.toNat ∧ newFd.toNat < FsState.maxOpenFds ∧ off0 ≤ allBytes.elim pos List.length⌝ ∗
      fdOwn newFd .full (descOf off0) ∗ stdinR
  haveI : ∀ (_ : BitVec 32) (_ : BitVec 64) (r : BitVec 64), SepNoTpidr (fdRes r) :=
    fun _ _ _ => by dsimp only [fdRes, stdinR]; infer_instance
  have hCore := fcntl_dupfd_cloexec_ok (onExit := onExit) (pl := pl)
    (preProp := fun fd32 arg => fd32 = 0#32 ∧ arg = 3#64 ∧ (closed &&& 1#3) = 0#3)
    (preRes := fdCredit 1 ∗ stdinR) (midRes := fun _ _ newFd => fdRes newFd)
    (postRes := fun _ _ newFd => fdRes newFd) hpl
    (fun pc0 rb hAl hNr hCmd ⟨hFd0, hArg3, hOpen⟩ => by
      have hCmd32 : rb.x1.truncate 32 = AsmCore.F_DUPFD_CLOEXEC_W32 := by rw [hCmd]; decide
      have hStep := Reaches.step_sys_fcntl_dupfd_stdin_from3 (onExit := onExit) (pc := pc0) (rb := rb)
        (pos := pos) (avail := avail) (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr)
        (closed := closed) hAl hNr hFd0 hOpen (Or.inr hCmd32) hArg3 allBytes
      have hClo : (rb.x1.truncate 32 == AsmCore.F_DUPFD_CLOEXEC_W32) = true := by rw [hCmd32]; decide
      rw [hClo] at hStep
      refine Reaches.conseq (by sep_perm) (fun _ => ?_) hStep
      refine sepConj_mono_right _ (sepExists_elim fun newFd => sepExists_elim fun off0 => pure_sepConj_elim_left fun ⟨h3, hLt, hOff⟩ => ?_)
      refine Entails.trans ?_ (sepExists_intro _ newFd)
      refine pure_sepConj_intro_left hLt (sepConj_mono_right _ ?_)
      refine Entails.trans ?_ (sepExists_intro _ off0)
      exact pure_sepConj_intro_left ⟨h3, hLt, hOff⟩ Entails.rfl)
    (fun _ _ newFd pc0 rb hAl hNr hFd hFdLt hCmd hArg => by
      dsimp only [fdRes]
      refine Reaches.mono_pre
        (P' := ∃ₛ off0 : Nat, ⌜3 ≤ newFd.toNat ∧ newFd.toNat < FsState.maxOpenFds ∧ off0 ≤ allBytes.elim pos List.length⌝ ∗
          (codeAt pc0 (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ fdOwn newFd .full (descOf off0))) ∗ stdinR)
        ?_ (Reaches.exists_left fun off0 => Reaches.pure_left fun ⟨h3, hLt, hOff⟩ => ?_)
      · refine Entails.trans
          (Q := (∃ₛ off0 : Nat, ⌜3 ≤ newFd.toNat ∧ newFd.toNat < FsState.maxOpenFds ∧ off0 ≤ allBytes.elim pos List.length⌝ ∗
            fdOwn newFd .full (descOf off0) ∗ stdinR) ∗ (codeAt pc0 (leBytes32 svc0InstrWord) ∗ regsOwn rb))
          (by sep_perm) ?_
        exact Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_mono fun _ => by sep_perm)
      · have hMax : FsState.maxOpenFds = 1024 := rfl
        have hFdZext : (rb.x0.truncate 32).zeroExtend 64 = newFd := by
          rw [hFd]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hCmd32 : rb.x1.truncate 32 = AsmCore.F_SETFD_W32 := by rw [hCmd]; decide
        have hStep := Reaches.step_sys_fcntl_stdio_setfd (onExit := onExit) (pc := pc0) (rb := rb)
          (fd := newFd) (desc := descOf off0) hAl hNr hFdZext (by omega) hCmd32 rfl
        have hClo : ((rb.x2 &&& 1#64) != 0#64) = true := by rw [hArg]; decide
        rw [hClo] at hStep; dsimp only [descOf] at hStep
        refine Reaches.conseq (Entails.refl _) (fun _ => ?_) (Reaches.frame (R := stdinR) hStep)
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
        refine Entails.trans (by sep_perm) (sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ off0)))
        exact pure_sepConj_intro_left ⟨h3, hLt, hOff⟩ Entails.rfl)
  refine AbiCallOk.conseq (Nat.le_refl 112) ?_ ?_ hCore
  · intro rb
    refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3⟩ => ?_
    exact pure_sepConj_intro_left ⟨⟨h0, h2, h3⟩, h1⟩ Entails.rfl
  · intro _ rb'
    dsimp only [fdRes]
    refine sepExists_elim fun off0 => pure_sepConj_elim_left fun ⟨h3, hLt, hOff⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
    refine Entails.trans ?_ (sepExists_intro _ off0)
    exact pure_sepConj_intro_left ⟨h3, hLt, hOff, rfl⟩ Entails.rfl

/-- `fcntl(fd, F_GETFD)` on a `.stdio` descriptor. -/
theorem fcntl_stdio_getfd_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (fd : BitVec 64) (dq : Dfrac) (desc : FdEntry)
    (hpl : FcntlPlacement pl) :
    AbiCallOk onExit (pl.symAddr "fcntl") (fcntlCtx pl)
      { stackNeed := 112
        pre := fun rb =>
          ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ fd.toNat < 2 ^ 31 ∧
            rb.x1.truncate 32 = AsmCore.F_GETFD_W32 ∧ desc.kind = .stdio⌝ ∗
          fdOwn fd dq desc
        post := fun _ rb' =>
          ⌜rb'.x0 = if desc.cloexec then 1#64 else 0#64⌝ ∗ fdOwn fd dq desc } :=
  fcntl_generic_a8_ok (onExit := onExit) (pl := pl) AsmCore.F_GETFD_W32
    _ (fun fd32 _ => fd32.zeroExtend 64 = fd ∧ fd.toNat < 2 ^ 31 ∧ desc.kind = .stdio)
    (fun _ ⟨h0, h1, h2, h3⟩ => ⟨⟨h0, h1, h3⟩, h2⟩)
    (fdOwn fd dq desc) (fun _ _ r => ⌜r = if desc.cloexec then 1#64 else 0#64⌝ ∗ fdOwn fd dq desc)
    hpl fun pc0 rb hAl hNr hCmd ⟨hFd, hLt, hKind⟩ =>
      fcntl_svc_det (by cases desc.cloexec <;> decide)
        (Reaches.step_sys_fcntl_stdio_getfd (onExit := onExit) (pc := pc0) (rb := rb)
          (fd := fd) (dq := dq) (desc := desc) hAl hNr hFd hLt hCmd hKind)

/-- `fcntl(fd, F_SETFD, arg)` on a `.stdio` descriptor. -/
theorem fcntl_stdio_setfd_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry)
    (hpl : FcntlPlacement pl) :
    AbiCallOk onExit (pl.symAddr "fcntl") (fcntlCtx pl)
      { stackNeed := 112
        pre := fun rb =>
          ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ fd.toNat < 2 ^ 31 ∧
            rb.x1.truncate 32 = AsmCore.F_SETFD_W32 ∧ desc.kind = .stdio⌝ ∗
          fdOwn fd .full desc
        post := fun rb rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗
          fdOwn fd .full { desc with cloexec := (rb.x2 &&& 1#64) != 0#64 } } :=
  fcntl_generic_a8_ok (onExit := onExit) (pl := pl) AsmCore.F_SETFD_W32
    _ (fun fd32 _ => fd32.zeroExtend 64 = fd ∧ fd.toNat < 2 ^ 31 ∧ desc.kind = .stdio)
    (fun _ ⟨h0, h1, h2, h3⟩ => ⟨⟨h0, h1, h3⟩, h2⟩)
    (fdOwn fd .full desc) (fun _ arg r => ⌜r = 0#64⌝ ∗ fdOwn fd .full { desc with cloexec := (arg &&& 1#64) != 0#64 })
    hpl fun pc0 rb hAl hNr hCmd ⟨hFd, hLt, hKind⟩ =>
      fcntl_svc_det (by decide)
        (Reaches.step_sys_fcntl_stdio_setfd (onExit := onExit) (pc := pc0) (rb := rb)
          (fd := fd) (desc := desc) hAl hNr hFd hLt hCmd hKind)

/-- `fcntl(fd, F_GETFD)` on a `.localFile` or `.localDir` descriptor. -/
theorem fcntl_file_getfd_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (fd : BitVec 64) (dq : Dfrac) (desc : FdEntry)
    (hpl : FcntlPlacement pl) :
    AbiCallOk onExit (pl.symAddr "fcntl") (fcntlCtx pl)
      { stackNeed := 112
        pre := fun rb =>
          ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ 0 < fd.toNat ∧ fd.toNat < 2 ^ 31 ∧
            rb.x1.truncate 32 = F_GETFD_W32 ∧
            (desc.kind = .localFile ∨ desc.kind = .localDir)⌝ ∗
          fdOwn fd dq desc
        post := fun _ rb' =>
          ⌜rb'.x0 = if desc.cloexec then 1#64 else 0#64⌝ ∗ fdOwn fd dq desc } :=
  fcntl_generic_a8_ok (onExit := onExit) (pl := pl) F_GETFD_W32
    _ (fun fd32 _ => fd32.zeroExtend 64 = fd ∧ 0 < fd.toNat ∧ fd.toNat < 2 ^ 31 ∧
        (desc.kind = .localFile ∨ desc.kind = .localDir))
    (fun _ ⟨h0, h1, h2, h3, h4⟩ => ⟨⟨h0, h1, h2, h4⟩, h3⟩)
    (fdOwn fd dq desc) (fun _ _ r => ⌜r = if desc.cloexec then 1#64 else 0#64⌝ ∗ fdOwn fd dq desc)
    hpl fun pc0 rb hAl hNr hCmd ⟨hFd, hPos, hLt, hKind⟩ =>
      fcntl_svc_det (by cases desc.cloexec <;> decide)
        (Reaches.step_sys_fcntl_getfd (onExit := onExit) (pc := pc0) (rb := rb)
          (fd := fd) (dq := dq) (desc := desc) hAl hNr hFd hPos hLt hCmd hKind)

/-- `fcntl(fd, F_SETFD, arg)` on a `.localFile` or `.localDir` descriptor. -/
theorem fcntl_file_setfd_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (fd : BitVec 64) (desc : FdEntry)
    (hpl : FcntlPlacement pl) :
    AbiCallOk onExit (pl.symAddr "fcntl") (fcntlCtx pl)
      { stackNeed := 112
        pre := fun rb =>
          ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ 0 < fd.toNat ∧ fd.toNat < 2 ^ 31 ∧
            rb.x1.truncate 32 = F_SETFD_W32 ∧
            (desc.kind = .localFile ∨ desc.kind = .localDir)⌝ ∗
          fdOwn fd .full desc
        post := fun rb rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗
          fdOwn fd .full { desc with cloexec := (rb.x2 &&& 1#64) != 0#64 } } :=
  fcntl_generic_a8_ok (onExit := onExit) (pl := pl) F_SETFD_W32
    _ (fun fd32 _ => fd32.zeroExtend 64 = fd ∧ 0 < fd.toNat ∧ fd.toNat < 2 ^ 31 ∧
        (desc.kind = .localFile ∨ desc.kind = .localDir))
    (fun _ ⟨h0, h1, h2, h3, h4⟩ => ⟨⟨h0, h1, h2, h4⟩, h3⟩)
    (fdOwn fd .full desc) (fun _ arg r => ⌜r = 0#64⌝ ∗ fdOwn fd .full { desc with cloexec := (arg &&& 1#64) != 0#64 })
    hpl fun pc0 rb hAl hNr hCmd ⟨hFd, hPos, hLt, hKind⟩ =>
      fcntl_svc_det (by decide)
        (Reaches.step_sys_fcntl_setfd (onExit := onExit) (pc := pc0) (rb := rb)
          (fd := fd) (desc := desc) hAl hNr hFd hPos hLt hCmd hKind)

/-- `fcntl(0, F_GETFL)` on open interactive `stdin`. -/
theorem fcntl_stdio_getfl_0_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (hpl : FcntlPlacement pl)
    (allBytes : Option (List (BitVec 8)) := none) :
    AbiCallOk onExit (pl.symAddr "fcntl") (fcntlCtx pl)
      { stackNeed := 112
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = 0#32 ∧ (closed &&& 1#3) = 0#3 ∧
            rb.x1.truncate 32 = AsmCore.F_GETFL_W32⌝ ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes
        post := fun _ rb' =>
          ⌜rb'.x0.toNat < 2 ^ 31 ∧ (rb'.x0.truncate 32).msb = false⌝ ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes } :=
  fcntl_generic_a8_ok (onExit := onExit) (pl := pl) AsmCore.F_GETFL_W32
    _ (fun fd32 _ => fd32 = 0#32 ∧ (closed &&& 1#3) = 0#3)
    (fun _ ⟨h0, h1, h2⟩ => ⟨⟨h0, h1⟩, h2⟩)
    (stdinInteractive pos avail queue kIn kOut kErr closed allBytes)
    (fun _ _ r => ⌜r.toNat < 2 ^ 31 ∧ (r.truncate 32).msb = false⌝ ∗
      stdinInteractive pos avail queue kIn kOut kErr closed allBytes)
    hpl fun pc0 rb hAl hNr hCmd ⟨hFd0, hOpen⟩ =>
      fcntl_svc_getfl_stdio
        (Reaches.step_sys_fcntl_getfl_stdio (onExit := onExit) (pc := pc0) (rb := rb)
          (pos := pos) (avail := avail) (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr)
          (closed := closed) hAl hNr hFd0 hOpen hCmd allBytes)

/-- `fcntl(fd, F_GETFL)` on a `.stdio` descriptor. -/
theorem fcntl_stdio_getfl_fd_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (fd : BitVec 64) (dq : Dfrac) (desc : FdEntry)
    (hpl : FcntlPlacement pl) :
    AbiCallOk onExit (pl.symAddr "fcntl") (fcntlCtx pl)
      { stackNeed := 112
        pre := fun rb =>
          ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ fd.toNat < 2 ^ 31 ∧
            rb.x1.truncate 32 = AsmCore.F_GETFL_W32 ∧ desc.kind = .stdio⌝ ∗
          fdOwn fd dq desc
        post := fun _ rb' =>
          ⌜rb'.x0.toNat < 2 ^ 31 ∧ (rb'.x0.truncate 32).msb = false⌝ ∗ fdOwn fd dq desc } :=
  fcntl_generic_a8_ok (onExit := onExit) (pl := pl) AsmCore.F_GETFL_W32
    _ (fun fd32 _ => fd32.zeroExtend 64 = fd ∧ fd.toNat < 2 ^ 31 ∧ desc.kind = .stdio)
    (fun _ ⟨h0, h1, h2, h3⟩ => ⟨⟨h0, h1, h3⟩, h2⟩)
    (fdOwn fd dq desc) (fun _ _ r => ⌜r.toNat < 2 ^ 31 ∧ (r.truncate 32).msb = false⌝ ∗ fdOwn fd dq desc)
    hpl fun pc0 rb hAl hNr hCmd ⟨hFd, hLt, hKind⟩ =>
      fcntl_svc_getfl_stdio
        (Reaches.step_sys_fcntl_getfl_stdio_fd (onExit := onExit) (pc := pc0) (rb := rb)
          (fd := fd) (dq := dq) (desc := desc) hAl hNr hFd hLt hCmd hKind)

/-- `fcntl(fd, F_GETFL)` on a `.localFile` or `.localDir` descriptor. -/
theorem fcntl_file_getfl_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (fd : BitVec 64) (dq : Dfrac) (desc : FdEntry)
    (hpl : FcntlPlacement pl) :
    AbiCallOk onExit (pl.symAddr "fcntl") (fcntlCtx pl)
      { stackNeed := 112
        pre := fun rb =>
          ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ fd.toNat < 2 ^ 31 ∧
            rb.x1.truncate 32 = AsmCore.F_GETFL_W32 ∧
            (desc.kind = .localFile ∨ desc.kind = .localDir)⌝ ∗
          fdOwn fd dq desc
        post := fun _ rb' =>
          ⌜rb'.x0 = AsmCore.fdStatusFlags arm64Abi desc⌝ ∗ fdOwn fd dq desc } :=
  fcntl_generic_a8_ok (onExit := onExit) (pl := pl) AsmCore.F_GETFL_W32
    _ (fun fd32 _ => fd32.zeroExtend 64 = fd ∧ fd.toNat < 2 ^ 31 ∧
        (desc.kind = .localFile ∨ desc.kind = .localDir))
    (fun _ ⟨h0, h1, h2, h3⟩ => ⟨⟨h0, h1, h3⟩, h2⟩)
    (fdOwn fd dq desc) (fun _ _ r => ⌜r = AsmCore.fdStatusFlags arm64Abi desc⌝ ∗ fdOwn fd dq desc)
    hpl fun pc0 rb hAl hNr hCmd ⟨hFd, hLt, hKind⟩ =>
      fcntl_svc_det (fdStatusFlags_lt_errThreshold desc)
        (Reaches.step_sys_fcntl_getfl (onExit := onExit) (pc := pc0) (rb := rb)
          (fd := fd) (dq := dq) (desc := desc) hAl hNr hFd hLt hCmd hKind)

end -- public section

end VerifiedLibraries.MuslRust.Interactive
