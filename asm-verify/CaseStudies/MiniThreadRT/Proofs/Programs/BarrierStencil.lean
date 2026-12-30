/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Spec.Top
import ProofLib.Arm64.Concurrent.Lib.ElfBridge
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Process.ElfInit
import ProofLib.Arm64.Process.FastElf
import ProofLib.Arm64.Object.ElfSlice
import ProofLib.Arm64.BV.Decode
import CaseStudies.MiniThreadRT.Generated.MtAtoms
import CaseStudies.MiniThreadRT.Generated.BarrierStencilAtoms
import CaseStudies.MiniThreadRT.Generated.BarrierStencilPlacement
import CaseStudies.MiniThreadRT.Proofs.Runtime.Impl
import CaseStudies.MiniThreadRT.Proofs.Programs.BarrierStencilMemSteps
import CaseStudies.MiniThreadRT.Proofs.Programs.BarrierStencilWorker
import CaseStudies.MiniThreadRT.Proofs.Programs.BarrierStencilMain

/-!
# Whole-Binary Multi-Threaded Panic-Freedom Proof for `barrier_stencil`

Links the parametric `start_to_panicFree_spec` proof against `miniThreadRTImpl` and the concrete
`barrier_stencil_c.elf` binary via `ElfBridge` to prove the closed top-level theorem
`barrierStencil_panicFree : CaseStudies.MiniThreadRT.BarrierStencilPanicFreeStmt`.
-/

set_option autoImplicit false

namespace CaseStudies.MiniThreadRT.Proofs.Programs.BarrierStencil

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Process AtomSep.MtIris Iris Iris.BI
open ProofLib.Arm64.Concurrent.Lib ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT
open CaseStudies.MiniThreadRT.Mt
open CaseStudies.MiniThreadRT.BarrierStencil
open CaseStudies.MiniThreadRT.Proofs.Runtime

/-! ## 1. Generic `CodeAtom` → Template & Relocation Bridges -/

private theorem getElem?_cons4 {α : Type} (b0 b1 b2 b3 : α) (rest : List α) (m : Nat) :
    (b0 :: b1 :: b2 :: b3 :: rest)[4 + m]? = rest[m]? := by
  rw [show 4 + m = m + 1 + 1 + 1 + 1 by omega]; rfl

private theorem word32OfBytesLE_add4 (b0 b1 b2 b3 : BitVec 8) (rest : List (BitVec 8)) (k : Nat) :
    Arm64.word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest) (4 + k) =
      Arm64.word32OfBytesLE rest k := by
  simp [Arm64.word32OfBytesLE, List.getD_eq_getElem?_getD,
    show 4 + k + 1 = 4 + (k + 1) by omega,
    show 4 + k + 2 = 4 + (k + 2) by omega,
    show 4 + k + 3 = 4 + (k + 3) by omega,
    getElem?_cons4]

private theorem bytesToWords32_getElem :
    ∀ (bs : List (BitVec 8)) (i : Nat) (hi : i < (bytesToWords32 bs).length),
      (bytesToWords32 bs)[i] = Arm64.word32OfBytesLE bs (4 * i)
  | [], i, hi => by simp [bytesToWords32] at hi
  | [_], i, hi => by simp [bytesToWords32] at hi
  | [_, _], i, hi => by simp [bytesToWords32] at hi
  | [_, _, _], i, hi => by simp [bytesToWords32] at hi
  | b0 :: b1 :: b2 :: b3 :: rest, 0, _ => by
    simp [bytesToWords32, Arm64.word32OfBytesLE, List.getD_eq_getElem?_getD]
  | b0 :: b1 :: b2 :: b3 :: rest, i + 1, hi => by
    have hi' : i < (bytesToWords32 rest).length := by simp [bytesToWords32] at hi; omega
    simp only [bytesToWords32, List.getElem_cons_succ]
    rw [bytesToWords32_getElem rest i hi',
      show 4 * (i + 1) = 4 + 4 * i by omega, word32OfBytesLE_add4]

private theorem bytesToWords32_eq_of_getElem {slice : List (BitVec 8)} {ws : List (BitVec 32)}
    (hlen : slice.length = 4 * ws.length)
    (hget : ∀ (i : Nat) (hi : i < ws.length), Arm64.word32OfBytesLE slice (4 * i) = ws[i]) :
    bytesToWords32 slice = ws := by
  apply List.ext_getElem
  · rw [bytesToWords32_length, hlen]; omega
  · intro i hi1 hi2
    rw [bytesToWords32_getElem slice i hi1]
    exact hget i hi2

private def checkUnrelocWords (atom : CodeAtom) (ws : List (BitVec 32)) (relocIdxs : List Nat) : Bool :=
  (List.range ws.length).all fun i =>
    if relocIdxs.contains i then true
    else relocSiteAt atom.relocs (4 * i) == none &&
         Arm64.word32OfBytesLE atom.bytes (4 * i) == ws[i]!

private def WordsAgree (sl : List (BitVec 8)) (relocIdxs : List Nat) :
    Nat → List (BitVec 32) → List (BitVec 32) → Prop
  | _, [], [] => True
  | i, w0 :: r0, w :: r =>
    (if relocIdxs.contains i then Arm64.word32OfBytesLE sl (4 * i) = w else w0 = w) ∧
    WordsAgree sl relocIdxs (i + 1) r0 r
  | _, _, _ => False

private theorem wordsAgree_length {sl : List (BitVec 8)} {relocIdxs : List Nat} :
    ∀ {k : Nat} {ws0 ws : List (BitVec 32)},
      WordsAgree sl relocIdxs k ws0 ws → ws.length = ws0.length
  | _, [], [], _ => rfl
  | _, _ :: _, _ :: _, h => by simp [wordsAgree_length h.2]
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim

private theorem wordsAgree_getElem {sl : List (BitVec 8)} {relocIdxs : List Nat} :
    ∀ {k : Nat} {ws0 ws : List (BitVec 32)} (_h : WordsAgree sl relocIdxs k ws0 ws)
      (i : Nat) (hi : i < ws.length) (hi0 : i < ws0.length),
      if relocIdxs.contains (k + i) then Arm64.word32OfBytesLE sl (4 * (k + i)) = ws[i]
      else ws0[i] = ws[i]
  | _, [], _, _, i, _, hi0 => by simp at hi0
  | _, _, [], _, i, hi, _ => by simp at hi
  | k, w0 :: r0, w :: r, h, 0, _, _ => by simpa using h.1
  | k, w0 :: r0, w :: r, h, i + 1, hi, hi0 => by
    have ih := wordsAgree_getElem h.2 i (by simp at hi; omega) (by simp at hi0; omega)
    simpa [show k + (i + 1) = k + 1 + i by omega] using ih

private theorem wordsAgree_self_nil (sl : List (BitVec 8)) :
    ∀ (k : Nat) (ws : List (BitVec 32)), WordsAgree sl [] k ws ws
  | _, [] => trivial
  | k, _ :: r => ⟨rfl, wordsAgree_self_nil sl (k + 1) r⟩

private theorem checkUnrelocWords_sound {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {ws0 ws : List (BitVec 32)} {relocIdxs : List Nat}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hlen0 : atom.bytes.length = 4 * ws0.length)
    (hchk : checkUnrelocWords atom ws0 relocIdxs = true)
    (hagree : WordsAgree slice relocIdxs 0 ws0 ws) :
    bytesToWords32 slice = ws := by
  obtain ⟨_, hslen, _, _, _⟩ := codeAtomRealizesSlice_bounds hreal
  have hlen : ws.length = ws0.length := wordsAgree_length hagree
  apply bytesToWords32_eq_of_getElem (by omega)
  intro i hi
  have hag := wordsAgree_getElem hagree i hi (hlen ▸ hi)
  simp only [Nat.zero_add] at hag
  cases hmem : relocIdxs.contains i
  · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at hag
    unfold checkUnrelocWords at hchk
    rw [List.all_eq_true] at hchk
    have hi_chk := hchk i (List.mem_range.mpr (hlen ▸ hi))
    simp only [hmem, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hi_chk
    obtain ⟨hnone, hw_eq⟩ := hi_chk
    rw [codeAtomRealizesSlice_noReloc hreal (by omega) (by omega) hnone, hw_eq]
    rw [← hag]; simp [hlen ▸ hi]
  · simp only [hmem, ↓reduceIte] at hag
    exact hag

private theorem writeReg64_readReg64_self (rb : MachineRegs) (rd : Reg) (v : BitVec 64)
    (hsp : rd ≠ .sp) (hzr : rd ≠ .xzr) (h31 : rd ≠ .gpr 31#5) :
    (rb.writeReg64 rd v).readReg64 rd = v := by
  cases rd with
  | sp => exact absurd rfl hsp
  | xzr => exact absurd rfl hzr
  | gpr n =>
    have hn : n ≠ 31#5 := fun h => h31 (by subst h; rfl)
    simp only [MachineRegs.writeReg64, MachineRegs.readReg64, MachineRegs.writeGpr, MachineRegs.readGpr]
    have hval : n.toNat ≠ 31 := fun h => hn (BitVec.eq_of_toNat_eq h)
    have hlt : n.toNat < 32 := n.isLt
    match hn' : n.toNat with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 => rfl
    | k + 31 => omega

private theorem writeReg64_overwrite (rb : MachineRegs) (rd : Reg) (v1 v2 : BitVec 64) :
    (rb.writeReg64 rd v1).writeReg64 rd v2 = rb.writeReg64 rd v2 := by
  cases rd with
  | sp => rfl
  | xzr => rfl
  | gpr n =>
    simp only [MachineRegs.writeReg64, MachineRegs.writeGpr]
    have hlt : n.toNat < 32 := n.isLt
    match hn' : n.toNat with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
    | k + 32 => omega

private theorem pageOf_add_lo12 (t : BitVec 64) :
    Arm64.Obj.pageOf t + (t &&& 0xfff#64) = t := by
  exact AtomSep.pageOf_add_lo12Of t

private def checkAdrpAddPair (atom : CodeAtom) (pl : LinkPlacement) (off : Nat)
    (pc : BitVec 64) (rd : Reg) (target : BitVec 64) : Bool :=
  match relaxableAdrpAddAt atom off with
  | some (rdBits, r1) =>
    let w0 := Arm64.word32OfBytesLE atom.bytes off
    let w1 := Arm64.word32OfBytesLE atom.bytes (off + 4)
    (pl.atomAddr atom.id + BitVec.ofNat 64 off == pc) &&
    (w0 &&& 0x9f000000#32 == 0x90000000#32) &&
    (w1 &&& 0xffc00000#32 == 0x91000000#32) &&
    (adrTemplate rdBits &&& 0x9f000000#32 == 0x10000000#32) &&
    decide (Reg.fromZRBits (w0.extractLsb' 0 5) = rd) &&
    decide (Reg.fromSPBits (w1.extractLsb' 0 5) = rd) &&
    decide (Reg.fromSPBits (w1.extractLsb' 5 5) = rd) &&
    decide (Reg.fromZRBits ((adrTemplate rdBits).extractLsb' 0 5) = rd) &&
    decide (rd ≠ .sp) && decide (rd ≠ .xzr) && decide (rd ≠ .gpr 31#5) &&
    (pl.resolveTarget r1.target r1.addend == target)
  | none => false

private theorem isAdrpAddPair_of_codeAtom {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat} {pc : BitVec 64} {rd : Reg} {target : BitVec 64}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hchk : checkAdrpAddPair atom pl off pc rd target = true) :
    IsAdrpAddPair pc rd target
      (Arm64.word32OfBytesLE slice off) (Arm64.word32OfBytesLE slice (off + 4)) := by
  unfold checkAdrpAddPair at hchk
  cases hpair : relaxableAdrpAddAt atom off with
  | none => simp [hpair] at hchk
  | some pr =>
    rcases pr with ⟨rdBits, r1⟩
    simp only [hpair, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpc, hw0⟩, hw1⟩, hadr⟩, hrd0⟩, hrd1⟩, hrn1⟩, hrda⟩, hsp⟩, hzr⟩, h31⟩, htgt⟩ := hchk
    have h := codeAtomRealizesSlice_adrpAdd hreal hpair
    dsimp only at h
    rw [htgt, hpc] at h
    obtain ⟨_, _, hcases⟩ := h
    intro rb
    rcases hcases with ⟨hrng, he0, he1⟩ | ⟨hrng, he0, he1⟩
    · -- Unrelaxed `ADRP + ADD`
      have hdec0 := decode_adrpWord (pc := pc) (target := target) hw0 hrng
      rw [hrd0] at hdec0
      have hdec1 := decode_addLo12Word (target := target) hw1
      rw [hrd1, hrn1] at hdec1
      let rb1 := rb.writeReg64 rd (Arm64.Obj.pageOf target)
      refine ⟨rb1, ?_, ?_⟩
      · simp only [evalPureWord?, he0, hdec0, isPureRegInstr, ↓reduceIte, evalPureInstr?_adrp]; rfl
      · simp only [evalPureWord?, he1, hdec1, isPureRegInstr, ↓reduceIte, evalPureInstr?_addLo12,
          show pc + 4#64 + 4#64 = pc + 8#64 by bv_omega]
        rw [show rb1.readReg64 rd = Arm64.Obj.pageOf target from
            writeReg64_readReg64_self rb rd _ hsp hzr h31,
          pageOf_add_lo12, writeReg64_overwrite]
    · -- Relaxed `NOP + ADR`
      have hdec1 := decode_adrWord (pc := pc + 4#64) (target := target) hadr hrng
      rw [hrda] at hdec1
      refine ⟨rb, ?_, ?_⟩
      · simp only [evalPureWord?, he0, decode_nopWord, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?]
      · simp only [evalPureWord?, he1, hdec1, isPureRegInstr, ↓reduceIte, evalPureInstr?_adr,
          show pc + 4#64 + 4#64 = pc + 8#64 by bv_omega]

private def checkBlWord (atom : CodeAtom) (pl : LinkPlacement) (off : Nat)
    (pc target : BitVec 64) : Bool :=
  match relocSiteAt atom.relocs off with
  | some r =>
    (pl.atomAddr atom.id + BitVec.ofNat 64 off == pc) &&
    !isInRelaxablePair atom off &&
    (r.kind == .call26) &&
    !pl.isUndefWeakTarget r.target &&
    (pl.veneerAt atom.id off == none) &&
    (Arm64.word32OfBytesLE atom.bytes off &&& 0xfc000000#32 == 0x94000000#32) &&
    (pl.resolveTarget r.target r.addend == target)
  | none => false

private theorem isBlWord_of_codeAtom {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat} {pc target : BitVec 64}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hchk : checkBlWord atom pl off pc target = true) :
    IsBlWord pc target (Arm64.word32OfBytesLE slice off) := by
  unfold checkBlWord at hchk
  cases hrel : relocSiteAt atom.relocs off with
  | none => simp [hrel] at hchk
  | some r =>
    simp only [hrel, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨hpc, hnotp⟩, hkind⟩, hdef⟩, hven⟩, hw0⟩, htgt⟩ := hchk
    have h := codeAtomRealizesSlice_singleReloc hreal hrel hnotp
    dsimp only at h
    obtain ⟨_, _, hrealW, _⟩ := h
    unfold singleRelocRealizesWord at hrealW
    dsimp only at hrealW
    rw [hkind, hdef, hven, htgt, hpc] at hrealW
    simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_none, Bool.and_eq_true,
      branchInRangeBV_iff, beq_iff_eq] at hrealW
    obtain ⟨hrng, hew⟩ := hrealW
    intro rb
    have hdec := decode_branchWord_bl (pc := pc) (dest := target) hw0 hrng
    simp only [evalPureWord?, hew, hdec, isPureRegInstr, ↓reduceIte, evalPureInstr?_branch_bl]
    rfl

private def checkBWord (atom : CodeAtom) (pl : LinkPlacement) (off : Nat)
    (pc target : BitVec 64) : Bool :=
  match relocSiteAt atom.relocs off with
  | some r =>
    (pl.atomAddr atom.id + BitVec.ofNat 64 off == pc) &&
    !isInRelaxablePair atom off &&
    (r.kind == .jump26) &&
    !pl.isUndefWeakTarget r.target &&
    (pl.veneerAt atom.id off == none) &&
    (Arm64.word32OfBytesLE atom.bytes off &&& 0xfc000000#32 == 0x14000000#32) &&
    (pl.resolveTarget r.target r.addend == target)
  | none => false

private theorem isBWord_of_codeAtom {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat} {pc target : BitVec 64}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hchk : checkBWord atom pl off pc target = true) :
    IsBWord pc target (Arm64.word32OfBytesLE slice off) := by
  unfold checkBWord at hchk
  cases hrel : relocSiteAt atom.relocs off with
  | none => simp [hrel] at hchk
  | some r =>
    simp only [hrel, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨hpc, hnotp⟩, hkind⟩, hdef⟩, hven⟩, hw0⟩, htgt⟩ := hchk
    have h := codeAtomRealizesSlice_singleReloc hreal hrel hnotp
    dsimp only at h
    obtain ⟨_, _, hrealW, _⟩ := h
    unfold singleRelocRealizesWord at hrealW
    dsimp only at hrealW
    rw [hkind, hdef, hven, htgt, hpc] at hrealW
    simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_none, Bool.and_eq_true,
      branchInRangeBV_iff, beq_iff_eq] at hrealW
    obtain ⟨hrng, hew⟩ := hrealW
    intro rb
    have hdec := decode_branchWord_b (pc := pc) (dest := target) hw0 hrng
    simp only [evalPureWord?, hew, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?]
    congr 1; congr 1; bv_omega

private theorem codeAtomRealizesSlice_of_check {hdrBytes : List (BitVec 8)} {fileOff : Nat}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (h : checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true) :
    codeAtomRealizesSlice atom pl slice = true := by
  unfold checkPhdrSliceCodeAtom at h
  simp only [Bool.and_eq_true] at h
  exact h.2

/-! ## 2. Concrete Addresses & Static Layout for `barrier_stencil_c.elf` -/

private def barrierStencilRtAddrs : MtRuntimeAddrs where
  startAddr := barrierStencilPl.atomAddr startAtom.id
  cMainAddr := barrierStencilPl.atomAddr c_mainAtom.id
  readStdinLimitAddr := barrierStencilPl.atomAddr mt_read_stdin_limitAtom.id
  spawnAddr := barrierStencilPl.atomAddr mt_spawnAtom.id
  memeqAddr := some (barrierStencilPl.atomAddr mt_memeqAtom.id)
  wgInitAddr := some (barrierStencilPl.atomAddr mt_wg_initAtom.id)
  wgAddAddr := some (barrierStencilPl.atomAddr mt_wg_addAtom.id)
  wgDoneAddr := some (barrierStencilPl.atomAddr mt_wg_doneAtom.id)
  wgWaitAddr := some (barrierStencilPl.atomAddr mt_wg_waitAtom.id)
  barrierInitAddr := some (barrierStencilPl.atomAddr mt_barrier_initAtom.id)
  barrierWaitAddr := some (barrierStencilPl.atomAddr mt_barrier_waitAtom.id)

private def barrierStencilProgAddrs : BarrierStencilAddrs where
  stencilStepRangeAddr := barrierStencilPl.atomAddr stencil_step_rangeAtom.id
  stencilWorkerAddr := barrierStencilPl.atomAddr stencil_workerAtom.id
  gDataAddr := barrierStencilPl.atomAddr g_dataAtom.id
  gBufAAddr := barrierStencilPl.atomAddr g_buf_aAtom.id
  gBufBAddr := barrierStencilPl.atomAddr g_buf_bAtom.id
  gRefAAddr := barrierStencilPl.atomAddr g_ref_aAtom.id
  gRefBAddr := barrierStencilPl.atomAddr g_ref_bAtom.id
  gBarAddr := barrierStencilPl.atomAddr g_barAtom.id
  gWgAddr := barrierStencilPl.atomAddr g_wgAtom.id
  gArgsAddr := barrierStencilPl.atomAddr g_argsAtom.id
  gStacksAddr := barrierStencilPl.atomAddr g_stacksAtom.id

private theorem barrierStencil_layout_ok : BarrierStencilLayoutOk barrierStencilProgAddrs where
  halignS := by decide
  hbarAlign := by decide
  hbarBound := by decide
  hwgAlign := by decide
  hwgBound := by decide
  hstacksAlign := by decide
  hstacksLow := by decide
  hstacksHigh := by decide

private def barrierStencilCarveIvs : List (BitVec 64 × Nat) :=
  [ (barrierStencilPl.atomAddr startAtom.id, startAtom.bytes.length),
    (barrierStencilPl.atomAddr mt_read_stdin_limitAtom.id, mt_read_stdin_limitAtom.bytes.length),
    (barrierStencilPl.atomAddr mt_spawnAtom.id, mt_spawnAtom.bytes.length),
    (barrierStencilPl.atomAddr mt_memeqAtom.id, mt_memeqAtom.bytes.length),
    (barrierStencilPl.atomAddr mt_mutex_lockAtom.id, mt_mutex_lockAtom.bytes.length),
    (barrierStencilPl.atomAddr mt_mutex_unlockAtom.id, mt_mutex_unlockAtom.bytes.length),
    (barrierStencilPl.atomAddr mt_wg_initAtom.id, mt_wg_initAtom.bytes.length),
    (barrierStencilPl.atomAddr mt_wg_addAtom.id, mt_wg_addAtom.bytes.length),
    (barrierStencilPl.atomAddr mt_wg_doneAtom.id, mt_wg_doneAtom.bytes.length),
    (barrierStencilPl.atomAddr mt_wg_waitAtom.id, mt_wg_waitAtom.bytes.length),
    (barrierStencilPl.atomAddr mt_barrier_initAtom.id, mt_barrier_initAtom.bytes.length),
    (barrierStencilPl.atomAddr mt_barrier_waitAtom.id, mt_barrier_waitAtom.bytes.length),
    (barrierStencilPl.atomAddr stencil_step_rangeAtom.id, stencil_step_rangeAtom.bytes.length),
    (barrierStencilPl.atomAddr stencil_workerAtom.id, stencil_workerAtom.bytes.length),
    (barrierStencilPl.atomAddr c_mainAtom.id, c_mainAtom.bytes.length),
    (barrierStencilPl.atomAddr g_dataAtom.id, g_dataAtom.size),
    (barrierStencilPl.atomAddr g_buf_aAtom.id, g_buf_aAtom.size),
    (barrierStencilPl.atomAddr g_buf_bAtom.id, g_buf_bAtom.size),
    (barrierStencilPl.atomAddr g_ref_aAtom.id, g_ref_aAtom.size),
    (barrierStencilPl.atomAddr g_ref_bAtom.id, g_ref_bAtom.size),
    (barrierStencilPl.atomAddr g_barAtom.id, g_barAtom.size),
    (barrierStencilPl.atomAddr g_wgAtom.id, g_wgAtom.size),
    (barrierStencilPl.atomAddr g_argsAtom.id, g_argsAtom.size),
    (barrierStencilPl.atomAddr g_stacksAtom.id, g_stacksAtom.size) ]

private theorem barrierStencil_carve_disjoint :
    ObjLink.rangesDisjointIn barrierStencilCarveIvs STACK_BASE_MIN = true := by
  decide +kernel

/-! ## 3. Code Provisioning for `stencil_worker` and `c_main` -/

private def stencilWorkerWordsZero : List (BitVec 32) :=
  stencilWorkerWords 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32

private def stencilWorkerRelocIdxs : List Nat :=
  [7, 8, 9, 10, 11, 12, 22, 24, 29, 30, 34]

private theorem stencilWorker_unreloc_ok :
    checkUnrelocWords stencil_workerAtom stencilWorkerWordsZero stencilWorkerRelocIdxs = true := by
  decide +kernel

private theorem stencilWorkerCode_of_codeAtom (sl : List (BitVec 8))
    (hreal : codeAtomRealizesSlice stencil_workerAtom barrierStencilPl sl = true) :
    ownMtFrag (Extra := MtStdExtra)
        (atTid mainTid (fragCodeAt (barrierStencilPl.atomAddr stencil_workerAtom.id) sl)) ⊢
      stencilWorkerCode barrierStencilProgAddrs barrierStencilRtAddrs := by
  let w1c := Arm64.word32OfBytesLE sl 0x1c
  let w20 := Arm64.word32OfBytesLE sl 0x20
  let w24 := Arm64.word32OfBytesLE sl 0x24
  let w28 := Arm64.word32OfBytesLE sl 0x28
  let w2c := Arm64.word32OfBytesLE sl 0x2c
  let w30 := Arm64.word32OfBytesLE sl 0x30
  let w58 := Arm64.word32OfBytesLE sl 0x58
  let w60 := Arm64.word32OfBytesLE sl 0x60
  let w74 := Arm64.word32OfBytesLE sl 0x74
  let w78 := Arm64.word32OfBytesLE sl 0x78
  let w88 := Arm64.word32OfBytesLE sl 0x88
  have hws : bytesToWords32 sl = stencilWorkerWords w1c w20 w24 w28 w2c w30 w58 w60 w74 w78 w88 := by
    apply checkUnrelocWords_sound hreal (by decide +kernel) stencilWorker_unreloc_ok
    dsimp only [WordsAgree, stencilWorkerWordsZero, stencilWorkerWords]
    repeat (first | exact True.intro | refine ⟨rfl, ?_⟩)
  have hpairA := isAdrpAddPair_of_codeAtom (off := 0x1c)
    (pc := barrierStencilProgAddrs.stencilWorkerAddr + 0x1c#64) (rd := .x19)
    (target := barrierStencilProgAddrs.gBufAAddr) hreal (by decide +kernel)
  have hpairB := isAdrpAddPair_of_codeAtom (off := 0x24)
    (pc := barrierStencilProgAddrs.stencilWorkerAddr + 0x24#64) (rd := .x23)
    (target := barrierStencilProgAddrs.gBufBAddr) hreal (by decide +kernel)
  have hpairBar := isAdrpAddPair_of_codeAtom (off := 0x2c)
    (pc := barrierStencilProgAddrs.stencilWorkerAddr + 0x2c#64) (rd := .x24)
    (target := barrierStencilProgAddrs.gBarAddr) hreal (by decide +kernel)
  have hblS := isBlWord_of_codeAtom (off := 0x58)
    (pc := barrierStencilProgAddrs.stencilWorkerAddr + 0x58#64)
    (target := barrierStencilProgAddrs.stencilStepRangeAddr) hreal (by decide +kernel)
  have hblB := isBlWord_of_codeAtom (off := 0x60)
    (pc := barrierStencilProgAddrs.stencilWorkerAddr + 0x60#64)
    (target := barrierStencilPl.atomAddr mt_barrier_waitAtom.id) hreal (by decide +kernel)
  have hpairWg := isAdrpAddPair_of_codeAtom (off := 0x74)
    (pc := barrierStencilProgAddrs.stencilWorkerAddr + 0x74#64) (rd := .x0)
    (target := barrierStencilProgAddrs.gWgAddr) hreal (by decide +kernel)
  have hbWg := isBWord_of_codeAtom (off := 0x88)
    (pc := barrierStencilProgAddrs.stencilWorkerAddr + 0x88#64)
    (target := barrierStencilPl.atomAddr mt_wg_doneAtom.id) hreal (by decide +kernel)
  have hcw := mtOwnCodeWords_of_codeAtom (Extra := MtStdExtra) hreal
  rw [hws] at hcw
  rw [stencilWorkerCode_eq]
  mt_start as hF
  mt_exists w1c; mt_exists w20; mt_exists w24; mt_exists w28; mt_exists w2c; mt_exists w30
  mt_exists w58; mt_exists w60; mt_exists w74; mt_exists w78; mt_exists w88
  mt_exists (barrierStencilPl.atomAddr mt_barrier_waitAtom.id)
  mt_exists (barrierStencilPl.atomAddr mt_wg_doneAtom.id)
  mt_splitl []
  · mt_pure
    exact ⟨by decide +kernel, rfl, rfl, hpairA, hpairB, hpairBar, hblS, hblB, hpairWg, hbWg⟩
  · mt_apply hcw; mt_exact hF

private def cMainRelocWordsZero : CMainRelocWords :=
  { w08 := 0#32, w0c := 0#32, w24 := 0#32, w34 := 0#32, w38 := 0#32, w3c := 0#32, w40 := 0#32
    w64 := 0#32, w68 := 0#32, w74 := 0#32, w78 := 0#32, w7c := 0#32, w84 := 0#32, w8c := 0#32
    w90 := 0#32, w94 := 0#32, w98 := 0#32, w9c := 0#32, wa0 := 0#32, wc4 := 0#32, wd4 := 0#32
    we8 := 0#32, wec := 0#32, wf0 := 0#32, wf8 := 0#32, wfc := 0#32, w100 := 0#32, w104 := 0#32
    w12c := 0#32, w13c := 0#32, w140 := 0#32, w144 := 0#32, w148 := 0#32, w150 := 0#32
    w170 := 0#32, w174 := 0#32, w178 := 0#32 }

private def cMainRelocIdxs : List Nat :=
  [2, 3, 9, 13, 14, 15, 16, 25, 26, 29, 30, 31, 33, 35, 36, 37, 38, 39, 40,
   49, 53, 58, 59, 60, 62, 63, 64, 65, 75, 79, 80, 81, 82, 84, 92, 93, 94]

private theorem cMain_unreloc_ok :
    checkUnrelocWords c_mainAtom (cMainWords cMainRelocWordsZero) cMainRelocIdxs = true := by
  decide +kernel

private theorem cMainCode_of_codeAtom (sl : List (BitVec 8))
    (hreal : codeAtomRealizesSlice c_mainAtom barrierStencilPl sl = true) :
    ownMtFrag (Extra := MtStdExtra)
        (atTid mainTid (fragCodeAt (barrierStencilPl.atomAddr c_mainAtom.id) sl)) ⊢
      cMainCode barrierStencilProgAddrs barrierStencilRtAddrs := by
  let rw : CMainRelocWords :=
    { w08 := Arm64.word32OfBytesLE sl 0x08, w0c := Arm64.word32OfBytesLE sl 0x0c
      w24 := Arm64.word32OfBytesLE sl 0x24
      w34 := Arm64.word32OfBytesLE sl 0x34, w38 := Arm64.word32OfBytesLE sl 0x38
      w3c := Arm64.word32OfBytesLE sl 0x3c, w40 := Arm64.word32OfBytesLE sl 0x40
      w64 := Arm64.word32OfBytesLE sl 0x64, w68 := Arm64.word32OfBytesLE sl 0x68
      w74 := Arm64.word32OfBytesLE sl 0x74
      w78 := Arm64.word32OfBytesLE sl 0x78, w7c := Arm64.word32OfBytesLE sl 0x7c
      w84 := Arm64.word32OfBytesLE sl 0x84
      w8c := Arm64.word32OfBytesLE sl 0x8c, w90 := Arm64.word32OfBytesLE sl 0x90
      w94 := Arm64.word32OfBytesLE sl 0x94, w98 := Arm64.word32OfBytesLE sl 0x98
      w9c := Arm64.word32OfBytesLE sl 0x9c, wa0 := Arm64.word32OfBytesLE sl 0xa0
      wc4 := Arm64.word32OfBytesLE sl 0xc4, wd4 := Arm64.word32OfBytesLE sl 0xd4
      we8 := Arm64.word32OfBytesLE sl 0xe8, wec := Arm64.word32OfBytesLE sl 0xec
      wf0 := Arm64.word32OfBytesLE sl 0xf0
      wf8 := Arm64.word32OfBytesLE sl 0xf8, wfc := Arm64.word32OfBytesLE sl 0xfc
      w100 := Arm64.word32OfBytesLE sl 0x100, w104 := Arm64.word32OfBytesLE sl 0x104
      w12c := Arm64.word32OfBytesLE sl 0x12c
      w13c := Arm64.word32OfBytesLE sl 0x13c, w140 := Arm64.word32OfBytesLE sl 0x140
      w144 := Arm64.word32OfBytesLE sl 0x144, w148 := Arm64.word32OfBytesLE sl 0x148
      w150 := Arm64.word32OfBytesLE sl 0x150
      w170 := Arm64.word32OfBytesLE sl 0x170, w174 := Arm64.word32OfBytesLE sl 0x174
      w178 := Arm64.word32OfBytesLE sl 0x178 }
  have hws : bytesToWords32 sl = cMainWords rw := by
    apply checkUnrelocWords_sound hreal (by decide +kernel) cMain_unreloc_ok
    dsimp only [WordsAgree, cMainWords, cMainRelocWordsZero]
    repeat (first | exact True.intro | refine ⟨rfl, ?_⟩)
  have hrel : CMainRelocsOk barrierStencilProgAddrs barrierStencilRtAddrs rw
      (barrierStencilPl.atomAddr mt_barrier_initAtom.id)
      (barrierStencilPl.atomAddr mt_wg_initAtom.id)
      (barrierStencilPl.atomAddr mt_wg_addAtom.id)
      (barrierStencilPl.atomAddr mt_wg_waitAtom.id)
      (barrierStencilPl.atomAddr mt_memeqAtom.id) :=
    { halign := by decide +kernel
      hbarInit := rfl, hwgInit := rfl, hwgAdd := rfl, hwgWait := rfl, hmemeq := rfl
      hpairData := isAdrpAddPair_of_codeAtom (off := 0x08) hreal (by decide +kernel)
      hblRead := isBlWord_of_codeAtom (off := 0x24) hreal (by decide +kernel)
      hpairBufA := isAdrpAddPair_of_codeAtom (off := 0x34) hreal (by decide +kernel)
      hpairRefA := isAdrpAddPair_of_codeAtom (off := 0x3c) hreal (by decide +kernel)
      hpairBar := isAdrpAddPair_of_codeAtom (off := 0x64) hreal (by decide +kernel)
      hblBarInit := isBlWord_of_codeAtom (off := 0x74) hreal (by decide +kernel)
      hpairWg1 := isAdrpAddPair_of_codeAtom (off := 0x78) hreal (by decide +kernel)
      hblWgInit := isBlWord_of_codeAtom (off := 0x84) hreal (by decide +kernel)
      hpairArgs := isAdrpAddPair_of_codeAtom (off := 0x8c) hreal (by decide +kernel)
      hpairStacks := isAdrpAddPair_of_codeAtom (off := 0x94) hreal (by decide +kernel)
      hpairWorker := isAdrpAddPair_of_codeAtom (off := 0x9c) hreal (by decide +kernel)
      hblWgAdd := isBlWord_of_codeAtom (off := 0xc4) hreal (by decide +kernel)
      hblSpawn := isBlWord_of_codeAtom (off := 0xd4) hreal (by decide +kernel)
      hpairWg2 := isAdrpAddPair_of_codeAtom (off := 0xe8) hreal (by decide +kernel)
      hblWgWait := isBlWord_of_codeAtom (off := 0xf0) hreal (by decide +kernel)
      hpairRefA2 := isAdrpAddPair_of_codeAtom (off := 0xf8) hreal (by decide +kernel)
      hpairRefB := isAdrpAddPair_of_codeAtom (off := 0x100) hreal (by decide +kernel)
      hblStep := isBlWord_of_codeAtom (off := 0x12c) hreal (by decide +kernel)
      hpairBufA2 := isAdrpAddPair_of_codeAtom (off := 0x13c) hreal (by decide +kernel)
      hpairRefA3 := isAdrpAddPair_of_codeAtom (off := 0x144) hreal (by decide +kernel)
      hblMemeq := isBlWord_of_codeAtom (off := 0x150) hreal (by decide +kernel) }
  have hcw := mtOwnCodeWords_of_codeAtom (Extra := MtStdExtra) hreal
  rw [hws] at hcw
  rw [cMainCode_eq]
  mt_start as hF
  mt_exists rw
  mt_exists (barrierStencilPl.atomAddr mt_barrier_initAtom.id)
  mt_exists (barrierStencilPl.atomAddr mt_wg_initAtom.id)
  mt_exists (barrierStencilPl.atomAddr mt_wg_addAtom.id)
  mt_exists (barrierStencilPl.atomAddr mt_wg_waitAtom.id)
  mt_exists (barrierStencilPl.atomAddr mt_memeqAtom.id)
  mt_splitl []
  · mt_pure; exact hrel
  · mt_apply hcw; mt_exact hF

/-! ## 4. Closed Whole-Binary Panic-Freedom Theorem (`barrierStencil_panicFree`) -/

private def barrierStencilFastDesc : FastElfCore.FastElfDesc :=
  { entry     := 0x1010214#64
    phdrVaddr := 0x1000040#64
    phent     := 56
    phnum     := 5
    segments  :=
      [ { start      := 0x1000000#64
          perm       := { r := true, w := false, x := false }
          regionSize := 4096
          fileStart  := 0
          fileLen    := 3904
          padLen     := 192
          nonAnonLen := 4096 }
      , { start      := 0x1010000#64
          perm       := { r := true, w := false, x := true }
          regionSize := 4096
          fileStart  := 0
          fileLen    := 3904
          padLen     := 192
          nonAnonLen := 4096 }
      , { start      := 0x1020000#64
          perm       := { r := true, w := true, x := false }
          regionSize := 0x59000
          fileStart  := 0
          fileLen    := 0
          padLen     := 0x59000
          nonAnonLen := 0 } ]
    brkStart  := 0x1079000#64 }

private theorem barrierStencil_parse_ok :
    ∃ img : ElfImage,
      ElfImage.parse barrierStencilBytes = .ok img ∧
      img.WellFormed = true ∧
      img.entry = barrierStencilPl.atomAddr startAtom.id ∧
      img.phdrVaddr = 0x1000040#64 ∧
      img.phent = 56 ∧
      img.phnum = 5 ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN :=
  FastElfCore.parseFor_ok_of_fastCheckElfDesc (cfg := Arm64.Process.arm64ElfCfg)
    (bytes := barrierStencilBytes) (desc := barrierStencilFastDesc) (bound := STACK_BASE_MIN)
    (by exact_refl_true) (by decide)

private noncomputable def barrierStencilSliceTree : SliceTree :=
  .node
    (.node
      (.node
        (.node (.leaf 0 (64 + 56 * 5) barrierStencilHdrBytes)
               (.leaf 0x1d8 mt_read_stdin_limitAtom.bytes.length barrierStencilMtReadStdinLimitSlice))
        (.node (.leaf 0x214 startAtom.bytes.length barrierStencilStartSlice)
               (.leaf 0x224 mt_memeqAtom.bytes.length barrierStencilMtMemeqSlice)))
      (.node
        (.node (.leaf 0x250 mt_mutex_lockAtom.bytes.length barrierStencilMtMutexLockSlice)
               (.leaf 0x260 mt_mutex_unlockAtom.bytes.length barrierStencilMtMutexUnlockSlice))
        (.node (.leaf 0x268 mt_wg_initAtom.bytes.length barrierStencilMtWgInitSlice)
               (.leaf 0x270 mt_wg_addAtom.bytes.length barrierStencilMtWgAddSlice))))
    (.node
      (.node
        (.node (.leaf 0x278 mt_wg_doneAtom.bytes.length barrierStencilMtWgDoneSlice)
               (.leaf 0x29c mt_wg_waitAtom.bytes.length barrierStencilMtWgWaitSlice))
        (.node (.leaf 0x2c8 mt_barrier_initAtom.bytes.length barrierStencilMtBarrierInitSlice)
               (.leaf 0x2d8 mt_barrier_waitAtom.bytes.length barrierStencilMtBarrierWaitSlice)))
      (.node
        (.node (.leaf 0x36c mt_spawnAtom.bytes.length barrierStencilMtSpawnSlice)
               (.leaf 0x3b4 stencil_step_rangeAtom.bytes.length barrierStencilStencilStepRangeSlice))
        (.node (.leaf 0x424 stencil_workerAtom.bytes.length barrierStencilStencilWorkerSlice)
               (.leaf 0x4b0 c_mainAtom.bytes.length barrierStencilCMainSlice))))

private theorem barrierStencil_slices_match :
    AllSlicesMatch barrierStencilBytes barrierStencilSliceTree :=
  checkSliceTree_sound (by exact_refl_true)

private theorem entails_of_eq {P Q : MtIPropFor MtStdExtra} (h : P = Q) : P ⊢ Q :=
  h ▸ .rfl

/-- Closed whole-binary multi-threaded panic-freedom theorem for `barrier_stencil_c.elf`. -/
public theorem barrierStencil_panicFree : CaseStudies.MiniThreadRT.BarrierStencilPanicFreeStmt := by
  obtain ⟨img, hparse, _, hentry, _, _, _, hbrk⟩ := barrierStencil_parse_ok
  have hm := barrierStencil_slices_match
  have hhdrEq : barrierStencilHdrBytes = barrierStencilBytes.take (64 + 56 * 5) := hm.1.1.1.1.2
  have hsRead : barrierStencilMtReadStdinLimitSlice = (barrierStencilBytes.drop 0x1d8).take mt_read_stdin_limitAtom.bytes.length := hm.1.1.1.2.2
  have hsStart : barrierStencilStartSlice = (barrierStencilBytes.drop 0x214).take startAtom.bytes.length := hm.1.1.2.1.2
  have hsMemeq : barrierStencilMtMemeqSlice = (barrierStencilBytes.drop 0x224).take mt_memeqAtom.bytes.length := hm.1.1.2.2.2
  have hsLock : barrierStencilMtMutexLockSlice = (barrierStencilBytes.drop 0x250).take mt_mutex_lockAtom.bytes.length := hm.1.2.1.1.2
  have hsUnlock : barrierStencilMtMutexUnlockSlice = (barrierStencilBytes.drop 0x260).take mt_mutex_unlockAtom.bytes.length := hm.1.2.1.2.2
  have hsWgInit : barrierStencilMtWgInitSlice = (barrierStencilBytes.drop 0x268).take mt_wg_initAtom.bytes.length := hm.1.2.2.1.2
  have hsWgAdd : barrierStencilMtWgAddSlice = (barrierStencilBytes.drop 0x270).take mt_wg_addAtom.bytes.length := hm.1.2.2.2.2
  have hsWgDone : barrierStencilMtWgDoneSlice = (barrierStencilBytes.drop 0x278).take mt_wg_doneAtom.bytes.length := hm.2.1.1.1.2
  have hsWgWait : barrierStencilMtWgWaitSlice = (barrierStencilBytes.drop 0x29c).take mt_wg_waitAtom.bytes.length := hm.2.1.1.2.2
  have hsBarInit : barrierStencilMtBarrierInitSlice = (barrierStencilBytes.drop 0x2c8).take mt_barrier_initAtom.bytes.length := hm.2.1.2.1.2
  have hsBarWait : barrierStencilMtBarrierWaitSlice = (barrierStencilBytes.drop 0x2d8).take mt_barrier_waitAtom.bytes.length := hm.2.1.2.2.2
  have hsSpawn : barrierStencilMtSpawnSlice = (barrierStencilBytes.drop 0x36c).take mt_spawnAtom.bytes.length := hm.2.2.1.1.2
  have hsStep : barrierStencilStencilStepRangeSlice = (barrierStencilBytes.drop 0x3b4).take stencil_step_rangeAtom.bytes.length := hm.2.2.1.2.2
  have hsWorker : barrierStencilStencilWorkerSlice = (barrierStencilBytes.drop 0x424).take stencil_workerAtom.bytes.length := hm.2.2.2.1.2
  have hsMain : barrierStencilCMainSlice = (barrierStencilBytes.drop 0x4b0).take c_mainAtom.bytes.length := hm.2.2.2.2.2
  -- Extract `codeAtomRealizesSlice` from each `checkPhdrSliceCodeAtom` witness once
  have hrealStart := codeAtomRealizesSlice_of_check barrierStencil_start_slice_ok
  have hrealRead := codeAtomRealizesSlice_of_check barrierStencil_mt_read_stdin_limit_slice_ok
  have hrealSpawn := codeAtomRealizesSlice_of_check barrierStencil_mt_spawn_slice_ok
  have hrealMemeq := codeAtomRealizesSlice_of_check barrierStencil_mt_memeq_slice_ok
  have hrealLock := codeAtomRealizesSlice_of_check barrierStencil_mt_mutex_lock_slice_ok
  have hrealUnlock := codeAtomRealizesSlice_of_check barrierStencil_mt_mutex_unlock_slice_ok
  have hrealWgInit := codeAtomRealizesSlice_of_check barrierStencil_mt_wg_init_slice_ok
  have hrealWgAdd := codeAtomRealizesSlice_of_check barrierStencil_mt_wg_add_slice_ok
  have hrealWgDone := codeAtomRealizesSlice_of_check barrierStencil_mt_wg_done_slice_ok
  have hrealWgWait := codeAtomRealizesSlice_of_check barrierStencil_mt_wg_wait_slice_ok
  have hrealBarInit := codeAtomRealizesSlice_of_check barrierStencil_mt_barrier_init_slice_ok
  have hrealBarWait := codeAtomRealizesSlice_of_check barrierStencil_mt_barrier_wait_slice_ok
  have hrealStep := codeAtomRealizesSlice_of_check barrierStencil_stencil_step_range_slice_ok
  have hrealWorker := codeAtomRealizesSlice_of_check barrierStencil_stencil_worker_slice_ok
  have hrealMain := codeAtomRealizesSlice_of_check barrierStencil_c_main_slice_ok
  refine mt_elf_partial_adequacy_loadState_cpu (Extra := MtStdExtra) MtCpuPre .gib64 hparse hbrk fun cpu inputs s0 hcpu hvalid _hauxv hload => ?_
  have hprops := elfLoadState_state_props hvalid hbrk hload
  have hsp : s0.sp.toNat % 16 = 0 := hprops.2.2.2.1
  have hstkRoom : 80 ≤ s0.sp.toNat - (inputs.init.stackTop.toNat - inputs.init.stackSize) := by
    have := hprops.2.2.2.2.1; omega
  -- Rewrite the postcondition to `MtPanicFreeExitPhi` and entry to `barrierStencilRtAddrs.startAddr`
  refine BIBase.Entails.trans
    (Q := wpStop Program.pureMem (termStop MtPanicFreeExitPhi) mainTid ⊤ barrierStencilRtAddrs.startAddr) ?_ (by
      have hphi : (fun (_ : MtState) (term : TermOutcome) (_ : List Arm64.Effect) =>
          match term with
          | .exited out => MtPanicFreePost inputs out ∧ True
          | .oom _ => False) = MtPanicFreeExitPhi := by
        funext ms term tr
        cases term <;> simp [MtPanicFreeExitPhi, MtPanicFreePost]
      change wpStop Program.pureMem (termStop MtPanicFreeExitPhi) mainTid ⊤
          (barrierStencilPl.atomAddr startAtom.id) ⊢ _
      rw [← hphi, ← hentry]
      exact Iris.fupd_intro (E := ⊤))
  mt_start as ⟨hFull, ⟨#hCpu, ⟨hSingle, ⟨#hTr, hEx⟩⟩⟩⟩
  -- Unpack `fullStateFragAtConc`
  mt_apply (ipm_elim_entails (loadState_fullStateFragAtConc_extract_with_stdin (Extra := MtStdExtra) .gib64 hvalid hbrk hload))
  mt_splitl [hFull]; · mt_exact hFull
  mt_intro ⟨hRegs, ⟨hTp, ⟨hSas, ⟨hSm, ⟨_, ⟨hStdin, ⟨hStdout, ⟨hStderr, ⟨hFs, hPool⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- Split initial memory pool at `STACK_BASE_MIN`
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_split_at_bound (Extra := MtStdExtra) s0.mem STACK_BASE_MIN)))
  mt_splitl [hPool]; · mt_exact hPool
  mt_intro ⟨hPoolLo, hPoolHi⟩
  -- Extract 80B main stack frame
  mt_apply (ipm_elim_entails (loadState_mainStack_ptsToBytes (Extra := MtStdExtra) hvalid hbrk hload 80 hstkRoom))
  mt_splitl [hPoolHi]; · mt_exact hPoolHi
  mt_intro hStk
  -- Batch-carve all 24 disjoint code + `.bss` intervals below `STACK_BASE_MIN`
  have hcarve := mtMemPool_carve_below (Extra := MtStdExtra) (m := s0.mem) (by decide) barrierStencil_carve_disjoint
  dsimp only [barrierStencilCarveIvs, List.map, sepBigMt] at hcarve
  mt_apply (ipm_elim_entails hcarve)
  mt_splitl [hPoolLo]; · mt_exact hPoolLo
  mt_intro ⟨hMStart, ⟨hMRead, ⟨hMSpawn, ⟨hMMemeq, ⟨hMLock, ⟨hMUnlock, ⟨hMWgI, ⟨hMWgA, ⟨hMWgD, ⟨hMWgW, ⟨hMBarI, ⟨hMBarW, ⟨hMStep, ⟨hMWork, ⟨hMMain, ⟨hMData, ⟨hMBufA, ⟨hMBufB, ⟨hMRefA, ⟨hMRefB, ⟨hMBar, ⟨hMWg, ⟨hMArgs, ⟨hMStacks, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- Convert carved code slices to `fragCodeAt`
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) hparse hload hhdrEq hsStart barrierStencil_start_slice_ok)))
  mt_splitl [hMStart]; · mt_exact hMStart
  mt_intro ⟨hFStart, _⟩
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) hparse hload hhdrEq hsRead barrierStencil_mt_read_stdin_limit_slice_ok)))
  mt_splitl [hMRead]; · mt_exact hMRead
  mt_intro ⟨hFRead, _⟩
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) hparse hload hhdrEq hsSpawn barrierStencil_mt_spawn_slice_ok)))
  mt_splitl [hMSpawn]; · mt_exact hMSpawn
  mt_intro ⟨hFSpawn, _⟩
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) hparse hload hhdrEq hsMemeq barrierStencil_mt_memeq_slice_ok)))
  mt_splitl [hMMemeq]; · mt_exact hMMemeq
  mt_intro ⟨hFMemeq, _⟩
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) hparse hload hhdrEq hsLock barrierStencil_mt_mutex_lock_slice_ok)))
  mt_splitl [hMLock]; · mt_exact hMLock
  mt_intro ⟨hFLock, _⟩
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) hparse hload hhdrEq hsUnlock barrierStencil_mt_mutex_unlock_slice_ok)))
  mt_splitl [hMUnlock]; · mt_exact hMUnlock
  mt_intro ⟨hFUnlock, _⟩
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) hparse hload hhdrEq hsWgInit barrierStencil_mt_wg_init_slice_ok)))
  mt_splitl [hMWgI]; · mt_exact hMWgI
  mt_intro ⟨hFWgI, _⟩
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) hparse hload hhdrEq hsWgAdd barrierStencil_mt_wg_add_slice_ok)))
  mt_splitl [hMWgA]; · mt_exact hMWgA
  mt_intro ⟨hFWgA, _⟩
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) hparse hload hhdrEq hsWgDone barrierStencil_mt_wg_done_slice_ok)))
  mt_splitl [hMWgD]; · mt_exact hMWgD
  mt_intro ⟨hFWgD, _⟩
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) hparse hload hhdrEq hsWgWait barrierStencil_mt_wg_wait_slice_ok)))
  mt_splitl [hMWgW]; · mt_exact hMWgW
  mt_intro ⟨hFWgW, _⟩
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) hparse hload hhdrEq hsBarInit barrierStencil_mt_barrier_init_slice_ok)))
  mt_splitl [hMBarI]; · mt_exact hMBarI
  mt_intro ⟨hFBarI, _⟩
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) hparse hload hhdrEq hsBarWait barrierStencil_mt_barrier_wait_slice_ok)))
  mt_splitl [hMBarW]; · mt_exact hMBarW
  mt_intro ⟨hFBarW, _⟩
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) hparse hload hhdrEq hsStep barrierStencil_stencil_step_range_slice_ok)))
  mt_splitl [hMStep]; · mt_exact hMStep
  mt_intro ⟨hFStep, _⟩
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) hparse hload hhdrEq hsWorker barrierStencil_stencil_worker_slice_ok)))
  mt_splitl [hMWork]; · mt_exact hMWork
  mt_intro ⟨hFWork, _⟩
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) hparse hload hhdrEq hsMain barrierStencil_c_main_slice_ok)))
  mt_splitl [hMMain]; · mt_exact hMMain
  mt_intro ⟨hFMain, _⟩
  -- Convert carved `.bss` slices to writable `ptsToBytes` (and `ptsTo32` for `g_wg`)
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrBssDataAtom (Extra := MtStdExtra) hparse hload hhdrEq barrierStencil_g_data_bss_ok)))
  mt_splitl [hMData]; · mt_exact hMData
  mt_intro hData
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrBssDataAtom (Extra := MtStdExtra) hparse hload hhdrEq barrierStencil_g_buf_a_bss_ok)))
  mt_splitl [hMBufA]; · mt_exact hMBufA
  mt_intro hBufA
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrBssDataAtom (Extra := MtStdExtra) hparse hload hhdrEq barrierStencil_g_buf_b_bss_ok)))
  mt_splitl [hMBufB]; · mt_exact hMBufB
  mt_intro hBufB
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrBssDataAtom (Extra := MtStdExtra) hparse hload hhdrEq barrierStencil_g_ref_a_bss_ok)))
  mt_splitl [hMRefA]; · mt_exact hMRefA
  mt_intro hRefA
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrBssDataAtom (Extra := MtStdExtra) hparse hload hhdrEq barrierStencil_g_ref_b_bss_ok)))
  mt_splitl [hMRefB]; · mt_exact hMRefB
  mt_intro hRefB
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrBssDataAtom (Extra := MtStdExtra) hparse hload hhdrEq barrierStencil_g_bar_bss_ok)))
  mt_splitl [hMBar]; · mt_exact hMBar
  mt_intro hBarB
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrBssDataAtom (Extra := MtStdExtra) hparse hload hhdrEq barrierStencil_g_wg_bss_ok)))
  mt_splitl [hMWg]; · mt_exact hMWg
  mt_intro hWgB
  mt_apply (ipm_elim_entails (entails_of_eq (ptsTo32_zero_of_ptsToBytes_replicate4 (Extra := MtStdExtra) barrierStencilProgAddrs.gWgAddr (.own 1))))
  mt_splitl [hWgB]; · mt_exact hWgB
  mt_intro hWg32
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrBssDataAtom (Extra := MtStdExtra) hparse hload hhdrEq barrierStencil_g_args_bss_ok)))
  mt_splitl [hMArgs]; · mt_exact hMArgs
  mt_intro hArgs
  mt_apply (ipm_elim_entails (entails_of_eq (mtMemPool_of_checkPhdrBssDataAtom (Extra := MtStdExtra) hparse hload hhdrEq barrierStencil_g_stacks_bss_ok)))
  mt_splitl [hMStacks]; · mt_exact hMStacks
  mt_intro hStacks
  -- Instantiate the parametric `start_to_panicFree_spec` with `miniThreadRTImpl barrierStencilRtAddrs`!
  mt_apply (start_to_panicFree_spec (Extra := MtStdExtra) (miniThreadRTImpl barrierStencilRtAddrs)
    (paddrs := barrierStencilProgAddrs) (rb := elfInitMachineRegs s0.sp) (ex := none)
    (dqTp := .discard) (dqFs := .own 1) (tp := 0#64) (sas := {}) (sm := 0#64)
    (rem := inputs.stdin) (outBs := [])
    (stkBs := List.replicate 80 0#8)
    (dataBs := List.replicate g_dataAtom.size 0#8)
    (bufABs := List.replicate g_buf_aAtom.size 0#8)
    (bufBBs := List.replicate g_buf_bAtom.size 0#8)
    (refABs := List.replicate g_ref_aAtom.size 0#8)
    (refBBs := List.replicate g_ref_bAtom.size 0#8)
    (barBs := List.replicate g_barAtom.size 0#8)
    (argsBs := List.replicate g_argsAtom.size 0#8)
    (stacksBs := List.replicate g_stacksAtom.size 0#8)
    (entries := (initFsState inputs).entries) (wgOld := 0#32)
    barrierStencil_layout_ok hsp
    (by rw [List.length_replicate])
    (by rw [List.length_replicate]; decide)
    (by rw [List.length_replicate]; decide)
    (by rw [List.length_replicate]; decide)
    (by rw [List.length_replicate]; decide)
    (by rw [List.length_replicate]; decide)
    (by rw [List.length_replicate]; decide)
    (by rw [List.length_replicate]; decide)
    (by rw [List.length_replicate]; decide))
  -- 1. Discharge `(miniThreadRTImpl barrierStencilRtAddrs).RuntimeCode` via `runtimeCode_of_atoms`
  mt_splitl [hFStart, hFRead, hFSpawn, hFMemeq, hFLock, hFUnlock, hFWgI, hFWgA, hFWgD, hFWgW, hFBarI, hFBarW]
  · mt_apply (runtimeCode_of_atoms (Extra := MtStdExtra) barrierStencilRtAddrs)
    mt_splitl []
    · mt_apply (mtCpuLse_of_profile (Extra := MtStdExtra) hcpu.2); mt_exact hCpu
    rw [mtRuntimeCodeFromAtoms_eq]
    dsimp only [barrierStencilRtAddrs]
    simp only [mtOptCode_none, mtOptCodeBound_none, mtOptSortU64Slot_none,
      mtOptChanSendSlot_none, mtOptChanRecvSlot_none, mtOptChanCloseSlot_none,
      mtOptCondWaitSlot_none, mt_emp_sep_eq, mt_sep_emp_eq]
    mt_splitl [hFStart, hFRead, hFSpawn, hFMemeq]
    · mt_splitl [hFStart]
      · have hst := mtStartSlot_of_codeAtom (Extra := MtStdExtra) (sym := "c_main")
          hrealStart (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        rw [show barrierStencilPl.symAddr "c_main" = barrierStencilPl.atomAddr c_mainAtom.id by decide +kernel] at hst
        mt_apply hst; mt_exact hFStart
      mt_splitl [hFRead]
      · mt_apply (mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) hrealRead (by decide +kernel) (by decide +kernel) (by decide +kernel))
        mt_exact hFRead
      mt_splitl [hFSpawn]
      · mt_apply (mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) hrealSpawn (by decide +kernel) (by decide +kernel) (by decide +kernel))
        mt_exact hFSpawn
      mt_apply (mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) hrealMemeq (by decide +kernel) (by decide +kernel) (by decide +kernel))
      mt_exact hFMemeq
    mt_splitl [hFWgI, hFWgA, hFWgD, hFWgW]
    · mt_splitl [hFWgI]
      · mt_apply (mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) hrealWgInit (by decide +kernel) (by decide +kernel) (by decide +kernel))
        mt_exact hFWgI
      mt_splitl [hFWgA]
      · mt_apply (mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) hrealWgAdd (by decide +kernel) (by decide +kernel) (by decide +kernel))
        mt_exact hFWgA
      mt_splitl [hFWgD]
      · mt_apply (mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) hrealWgDone (by decide +kernel) (by decide +kernel) (by decide +kernel))
        mt_exact hFWgD
      mt_apply (mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) hrealWgWait (by decide +kernel) (by decide +kernel) (by decide +kernel))
      mt_exact hFWgW
    · mt_splitl [hFBarI]
      · mt_apply (mtCodeSlotBound_of_noReloc_codeAtom (Extra := MtStdExtra) (n := 16)
          hrealBarInit (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
        mt_exact hFBarI
      mt_apply (mtBarrierWaitSlot_of_codeAtom (Extra := MtStdExtra) hrealBarWait hrealLock hrealUnlock
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      mt_splitl [hFBarW]; · mt_exact hFBarW
      mt_splitl [hFLock]; · mt_exact hFLock
      mt_exact hFUnlock
  -- 2. Discharge program code (`stencil_step_range`, `stencil_worker`, `c_main`)
  mt_splitl [hFStep]
  · have hstepCw := mtOwnCodeWords_of_codeAtom (Extra := MtStdExtra) hrealStep
    have hstepEq : bytesToWords32 barrierStencilStencilStepRangeSlice = stencilStepRangeWords :=
      checkUnrelocWords_sound hrealStep (by decide +kernel)
        (ws0 := stencilStepRangeWords) (relocIdxs := []) (by decide +kernel)
        (wordsAgree_self_nil _ 0 _)
    rw [hstepEq] at hstepCw
    mt_apply hstepCw; mt_exact hFStep
  mt_splitl [hFWork]
  · mt_apply (stencilWorkerCode_of_codeAtom barrierStencilStencilWorkerSlice hrealWorker); mt_exact hFWork
  mt_splitl [hFMain]
  · mt_apply (cMainCode_of_codeAtom barrierStencilCMainSlice hrealMain); mt_exact hFMain
  -- 3. Frame remaining runtime & `.bss` resources
  mt_splitl []; · mt_exact hTr
  mt_splitl [hSingle]; · mt_exact hSingle
  mt_splitl [hRegs]; · mt_exact hRegs
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hTp]; · mt_exact hTp
  mt_splitl [hSas]; · mt_exact hSas
  mt_splitl [hSm]; · mt_exact hSm
  mt_splitl [hStdin]; · mt_exact hStdin
  mt_splitl [hStdout]; · mt_exact hStdout
  mt_splitl [hStderr]; · mt_exact hStderr
  mt_splitl [hFs]; · mt_exact hFs
  mt_splitl [hStk]; · mt_exact hStk
  mt_splitl [hData]; · mt_exact hData
  mt_splitl [hBufA]; · mt_exact hBufA
  mt_splitl [hBufB]; · mt_exact hBufB
  mt_splitl [hRefA]; · mt_exact hRefA
  mt_splitl [hRefB]; · mt_exact hRefB
  mt_splitl [hBarB]; · mt_exact hBarB
  mt_splitl [hWg32]; · mt_exact hWg32
  mt_splitl [hArgs]; · mt_exact hArgs
  mt_exact hStacks

end CaseStudies.MiniThreadRT.Proofs.Programs.BarrierStencil
