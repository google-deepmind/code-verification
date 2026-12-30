/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Object.Types
public import CaseStudies.MiniThreadRT.Proofs.Programs.GoroutinePipeMemSteps
import ProofLib.Arm64.Object.ElfSlice
import ProofLib.Arm64.BV.Decode
import ProofLib.Core.Pure.Bytes

/-!
# `CodeAtom` Step Combinators & Byte-Copy Loop Spec (`GoroutinePipeAtomSteps`)

Relocation-aware `CodeAtom` step combinators (`wpStop_atom_pure`, `wpStop_atom_pure_later`,
`wpStop_atom_adrpAdd`, `wpStop_atom_call26`, `wpStop_atom_jump26`) plus the verified 4-instruction
byte-copy loop `copy_loop_spec`, parametric over any Iris camera stack `Extra`.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.GoroutinePipe

open Arm64 Arm64.Process
open AtomSep AtomSep.MtIris AtomSep.ObjLink
open ProofLib.Arm64.Concurrent.Lib ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI

/-! ## 1. `CodeAtom` Step Combinators (Non-Relocated, `ADRP+ADD`/`NOP+ADR`, `BL`, `B`) -/

private theorem codeWord_of_fragCodeAt_word32 {Extra : Nat → Iris.GFunctor}
    {pc : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    (hfit : off + 4 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt pc bs)) ⊢
      codeWord (pc + BitVec.ofNat 64 off) (Arm64.word32OfBytesLE bs off) :=
  codeWord_of_fragCodeAt_offset hfit hlen (AtomSep.Pure.leBytes32_word32OfBytesLE hfit).symm

/-- Extract `codeWord (pl.atomAddr atom.id + off) w` for any non-relocated word in `atom`. -/
public theorem codeWord_of_atom_noReloc {Extra : Nat → Iris.GFunctor}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hoff4 : off % 4 = 0) (hfit : off + 4 ≤ atom.bytes.length)
    (hnoRel : relocSiteAt atom.relocs off = none)
    (hw : Arm64.word32OfBytesLE atom.bytes off = w) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ⊢
      codeWord (pl.atomAddr atom.id + BitVec.ofNat 64 off) w := by
  obtain ⟨_, hlen_eq, _, hbound, _⟩ := codeAtomRealizesSlice_bounds hreal
  have hno := codeAtomRealizesSlice_noReloc hreal hoff4 hfit hnoRel
  rw [← hw, ← hno]
  exact codeWord_of_fragCodeAt_word32 (by omega) (by omega)

/-- Step a single non-relocated pure instruction at `off` in `atom`. -/
public theorem wpStop_atom_pure {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {w : BitVec 32} {pc' : BitVec 64} {rb rb' : MachineRegs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign : (pl.atomAddr atom.id).toNat % 4 = 0)
    (hoff4 : off % 4 = 0) (hfit : off + 4 ≤ atom.bytes.length)
    (hnoRel : relocSiteAt atom.relocs off = none)
    (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (heval : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off) w rb = some (pc', rb')) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 off) := by
  have hal : (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    have h1 := BitVec.toNat_add (pl.atomAddr atom.id) (BitVec.ofNat 64 off)
    have h2 : (BitVec.ofNat 64 off).toNat % 4 = 0 := by rw [BitVec.toNat_ofNat]; omega
    omega
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, hK⟩⟩⟩
  mt_apply (entails_cut (codeWord_of_atom_noReloc hreal hoff4 hfit hnoRel hw))
  mt_splitl []; · mt_exact hCode
  mt_intro #hW
  mt_apply (wpStop_pure_step hal heval)
  mt_frame

/-- Later-stripping variant of `wpStop_atom_pure` for `mt_loeb` loops. -/
public theorem wpStop_atom_pure_later {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {w : BitVec 32} {pc' : BitVec 64} {rb rb' : MachineRegs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign : (pl.atomAddr atom.id).toNat % 4 = 0)
    (hoff4 : off % 4 = 0) (hfit : off + 4 ≤ atom.bytes.length)
    (hnoRel : relocSiteAt atom.relocs off = none)
    (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (heval : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off) w rb = some (pc', rb')) :
    Iris.BI.Entails
      iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ∗
            erasedTrace ∗ regsOwnAt tid rb ∗
            BIBase.later iprop(regsOwnAt tid rb' -∗ wpStop prog stop tid E pc'))
      (wpStop prog stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 off)) := by
  have hal : (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    have h1 := BitVec.toNat_add (pl.atomAddr atom.id) (BitVec.ofNat 64 off)
    have h2 : (BitVec.ofNat 64 off).toNat % 4 = 0 := by rw [BitVec.toNat_ofNat]; omega
    omega
  have hone := wpOneStep_evalPureWord (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpStop prog stop) (tid := tid) (E := E) hal heval
  have hcode := codeWord_of_atom_noReloc (Extra := Extra) hreal hoff4 hfit hnoRel hw
  refine wpStop_step_run_later hone
    (L := iprop(regsOwnAt tid rb' -∗ wpStop prog stop tid E pc'))
    (R := iprop(emp)) ?_ ?_
  · mt_start as ⟨#hC, ⟨#hEr, ⟨hR, hK⟩⟩⟩
    mt_splitl [hR]
    · mt_splitl []
      · mt_apply hcode; mt_exact hC
      mt_frame
    mt_splitl [hK]
    · mt_exact hK
    mt_frame
  · mt_start as ⟨_, ⟨hR', ⟨hK, _⟩⟩⟩
    mt_specialize hK with hR'
    mt_exact hK

private theorem readReg64_writeReg64_same (rb : MachineRegs) (rd : Reg) (v : BitVec 64)
    (hne : rd ≠ .xzr) (h31 : rd ≠ .gpr 31#5) : (rb.writeReg64 rd v).readReg64 rd = v := by
  cases rd with
  | xzr => exact absurd rfl hne
  | sp => rfl
  | gpr r =>
    have hr : r ≠ 31#5 := fun h => h31 (congrArg Reg.gpr h)
    simp [MachineRegs.writeReg64, MachineRegs.readReg64, MachineRegs.readGpr_writeGpr,
      beq_false_of_ne hr]

private theorem writeReg64_writeReg64_same (rb : MachineRegs) (rd : Reg) (v1 v2 : BitVec 64) :
    (rb.writeReg64 rd v1).writeReg64 rd v2 = rb.writeReg64 rd v2 := by
  cases rd with
  | xzr => rfl
  | sp => rfl
  | gpr r =>
    rcases r with ⟨⟨n, hn⟩⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
    | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _
    | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => rfl
    | _ + 32, hn => omega

/-- Step a relaxable `ADRP+ADD` (or `ld.lld`-relaxed `NOP+ADR`) pair at `off` in `atom`,
    loading `pl.resolveTarget r1.target r1.addend` into `rd` and advancing `pc` by `8`. -/
public theorem wpStop_atom_adrpAdd {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {rdBits : BitVec 32} {r1 : RelocSite} {rd : Reg} {rb : MachineRegs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign : (pl.atomAddr atom.id).toNat % 4 = 0)
    (hpair : relaxableAdrpAddAt atom off = some (rdBits, r1))
    (hw0 : Arm64.word32OfBytesLE atom.bytes off &&& 0x9f000000#32 = 0x90000000#32)
    (hw1 : Arm64.word32OfBytesLE atom.bytes (off + 4) &&& 0xffc00000#32 = 0x91000000#32)
    (hrd0 : Reg.fromZRBits ((Arm64.word32OfBytesLE atom.bytes off).extractLsb' 0 5) = rd)
    (hrd1 : Reg.fromSPBits ((Arm64.word32OfBytesLE atom.bytes (off + 4)).extractLsb' 0 5) = rd)
    (hrn1 : Reg.fromSPBits ((Arm64.word32OfBytesLE atom.bytes (off + 4)).extractLsb' 5 5) = rd)
    (hrd_adr : Reg.fromZRBits ((adrTemplate rdBits).extractLsb' 0 5) = rd)
    (hrd_ne_xzr : rd ≠ .xzr) (hrd_ne_31 : rd ≠ .gpr 31#5) :
    let base := pl.atomAddr atom.id
    let target := pl.resolveTarget r1.target r1.addend
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt base slice)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid (rb.writeReg64 rd target) -∗
            wpStop prog stop tid E (base + BitVec.ofNat 64 (off + 8)))) ⊢
      wpStop prog stop tid E (base + BitVec.ofNat 64 off) := by
  dsimp only
  obtain ⟨_, hlen_eq, _, hbound, _⟩ := codeAtomRealizesSlice_bounds hreal
  obtain ⟨hoff4, hfit8, hcases⟩ := codeAtomRealizesSlice_adrpAdd hreal hpair
  have hal0 : (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    have := BitVec.toNat_add (pl.atomAddr atom.id) (BitVec.ofNat 64 off)
    have : (BitVec.ofNat 64 off).toNat % 4 = 0 := by rw [BitVec.toNat_ofNat]; omega
    omega
  have hal1 : (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4)).toNat % 4 = 0 := by
    have := BitVec.toNat_add (pl.atomAddr atom.id) (BitVec.ofNat 64 (off + 4))
    have : (BitVec.ofNat 64 (off + 4)).toNat % 4 = 0 := by rw [BitVec.toNat_ofNat]; omega
    omega
  have hpc4 : pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64 =
      pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) := by bv_omega
  have hpc8 : pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) + 4#64 =
      pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8) := by bv_omega
  have hlen_le64 : slice.length ≤ 2 ^ 64 := by
    have h48 : (2 ^ 48 : Nat) ≤ 2 ^ 64 := by decide
    omega
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, hK⟩⟩⟩
  mt_apply (entails_cut (codeWord_of_fragCodeAt_word32 (pc := pl.atomAddr atom.id) (off := off) (by omega) hlen_le64))
  mt_splitl []; · mt_exact hCode
  mt_intro #hW0
  mt_apply (entails_cut (codeWord_of_fragCodeAt_word32 (pc := pl.atomAddr atom.id) (off := off + 4) (by omega) hlen_le64))
  mt_splitl []; · mt_exact hCode
  mt_intro #hW1
  rcases hcases with ⟨hadrp, heq0, heq1⟩ | ⟨hadr, heq0, heq1⟩
  · obtain ⟨inst0, hdec0, hev0⟩ := decode_adrpWord_eval (rb := rb) hw0 hadrp
    rw [hrd0] at hev0
    have heval0 : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (Arm64.word32OfBytesLE slice off) rb =
        some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4),
              rb.writeReg64 rd (Arm64.Obj.pageOf (pl.resolveTarget r1.target r1.addend))) := by
      dsimp only [evalPureWord?]; rw [heq0, hdec0]
      have hp0 : isPureRegInstr inst0 = true := by
        have hd := decode_adrpWord hw0 hadrp; rw [hdec0] at hd; cases hd; rfl
      simp only [hp0, ↓reduceIte]; simpa [hpc4] using hev0
    mt_apply (wpStop_pure_step hal0 heval0)
    mt_splitl []; · mt_exact hW0
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    let rb1 := rb.writeReg64 rd (Arm64.Obj.pageOf (pl.resolveTarget r1.target r1.addend))
    obtain ⟨inst1, hdec1, hev1⟩ := decode_addLo12Word_eval (pc := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (target := pl.resolveTarget r1.target r1.addend) (rb := rb1) hw1
    rw [hrd1, hrn1] at hev1
    have hread : rb1.readReg64 rd = Arm64.Obj.pageOf (pl.resolveTarget r1.target r1.addend) :=
      readReg64_writeReg64_same rb rd _ hrd_ne_xzr hrd_ne_31
    have hpage_add : Arm64.Obj.pageOf (pl.resolveTarget r1.target r1.addend) +
        (pl.resolveTarget r1.target r1.addend &&& 0xfff#64) =
        pl.resolveTarget r1.target r1.addend :=
      AtomSep.pageOf_add_lo12Of (pl.resolveTarget r1.target r1.addend)
    have hwr : rb1.writeReg64 rd (pl.resolveTarget r1.target r1.addend) =
        rb.writeReg64 rd (pl.resolveTarget r1.target r1.addend) :=
      writeReg64_writeReg64_same rb rd _ _
    have heval1 : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (Arm64.word32OfBytesLE slice (off + 4)) rb1 =
        some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8),
              rb.writeReg64 rd (pl.resolveTarget r1.target r1.addend)) := by
      dsimp only [evalPureWord?]; rw [heq1, hdec1]
      have hp1 : isPureRegInstr inst1 = true := by
        have hd := decode_addLo12Word hw1 (target := pl.resolveTarget r1.target r1.addend)
        rw [hdec1] at hd; cases hd; rfl
      simp only [hp1, ↓reduceIte]; rw [hev1, hread, hpage_add, hwr, hpc8]
    mt_apply (wpStop_pure_step hal1 heval1)
    mt_splitl []; · mt_exact hW1
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_exact hK
  · have heval0 : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (Arm64.word32OfBytesLE slice off) rb =
        some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4), rb) := by
      dsimp only [evalPureWord?]; rw [heq0, show Arm64.decode nopWord = some .nop by decide]
      simp [isPureRegInstr, AtomSep.evalPureInstr?, hpc4]
    mt_apply (wpStop_pure_step hal0 heval0)
    mt_splitl []; · mt_exact hW0
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_intro hR
    have hadr_hdr : adrTemplate rdBits &&& 0x9f000000#32 = 0x10000000#32 := by
      unfold adrTemplate
      rw [BitVec.and_or_distrib_right, BitVec.and_assoc,
          show (0x1f#32 &&& 0x9f000000#32 : BitVec 32) = 0#32 by decide,
          BitVec.and_zero, BitVec.or_zero]
      decide
    rw [hpc4] at hadr heq1
    obtain ⟨inst1, hdec1, hev1⟩ := decode_adrWord_eval (rb := rb) hadr_hdr hadr
    rw [hrd_adr] at hev1
    have heval1 : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (Arm64.word32OfBytesLE slice (off + 4)) rb =
        some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8),
              rb.writeReg64 rd (pl.resolveTarget r1.target r1.addend)) := by
      dsimp only [evalPureWord?]; rw [heq1, hdec1]
      have hp1 : isPureRegInstr inst1 = true := by
        have hd := decode_adrWord hadr_hdr hadr; rw [hdec1] at hd; cases hd; rfl
      simp only [hp1, ↓reduceIte]; simpa [hpc8] using hev1
    mt_apply (wpStop_pure_step hal1 heval1)
    mt_splitl []; · mt_exact hW1
    mt_splitl []; · mt_exact hEr
    mt_splitl [hR]; · mt_exact hR
    mt_exact hK

/-- Step a `.call26` (`BL sym`) relocation at `off` in `atom`. -/
public theorem wpStop_atom_call26 {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {sym : String} {rb : MachineRegs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign : (pl.atomAddr atom.id).toNat % 4 = 0)
    (hrel : relocSiteAt atom.relocs off = some { offset := off, kind := .call26, target := .sym sym false, addend := 0 })
    (hnp : isInRelaxablePair atom off = false)
    (hw : Arm64.word32OfBytesLE atom.bytes off = 0x94000000#32)
    (hdef : pl.isUndefWeakTarget (.sym sym false) = false)
    (hnoven : pl.veneerAt atom.id off = none) :
    let base := pl.atomAddr atom.id
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt base slice)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid { rb with x30 := base + BitVec.ofNat 64 (off + 4) } -∗
            wpStop prog stop tid E (pl.symAddr sym))) ⊢
      wpStop prog stop tid E (base + BitVec.ofNat 64 off) := by
  dsimp only
  obtain ⟨_, hlen_eq, _, hbound, _⟩ := codeAtomRealizesSlice_bounds hreal
  obtain ⟨hoff4, hfit, hsingle, _⟩ := codeAtomRealizesSlice_singleReloc hreal hrel hnp
  simp only [singleRelocRealizesWord, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hdef, Bool.false_eq_true, ↓reduceIte,
    hnoven, Option.getD_none, hw, Bool.and_eq_true, beq_iff_eq] at hsingle
  have hal : (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    have := BitVec.toNat_add (pl.atomAddr atom.id) (BitVec.ofNat 64 off)
    have : (BitVec.ofNat 64 off).toNat % 4 = 0 := by rw [BitVec.toNat_ofNat]; omega
    omega
  have hpc4 : pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64 =
      pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) := by bv_omega
  obtain ⟨inst, hdec, hev⟩ := decode_branchWord_bl_eval (w := 0x94000000#32) (rb := rb)
    (by decide) ((branchInRangeBV_iff _ _).mp hsingle.1)
  have heval : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (Arm64.word32OfBytesLE slice off) rb =
      some (pl.symAddr sym, { rb with x30 := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) }) := by
    dsimp only [evalPureWord?]; rw [hsingle.2, hdec]
    have hp : isPureRegInstr inst = true := by
      have hd := decode_branchWord_bl (w := 0x94000000#32) (by decide) ((branchInRangeBV_iff _ _).mp hsingle.1)
      rw [hdec] at hd; cases hd; rfl
    simp only [hp, ↓reduceIte]; simpa [hpc4] using hev
  have hlen_le64 : slice.length ≤ 2 ^ 64 := by
    have h48 : (2 ^ 48 : Nat) ≤ 2 ^ 64 := by decide
    omega
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, hK⟩⟩⟩
  mt_apply (entails_cut (codeWord_of_fragCodeAt_word32 (off := off) (by omega) hlen_le64))
  mt_splitl []; · mt_exact hCode
  mt_intro #hW
  mt_apply (wpStop_pure_step hal heval); mt_frame

/-- Step a `.jump26` (`B sym`) tail-call relocation at `off` in `atom`. -/
public theorem wpStop_atom_jump26 {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {sym : String} {rb : MachineRegs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign : (pl.atomAddr atom.id).toNat % 4 = 0)
    (hrel : relocSiteAt atom.relocs off = some { offset := off, kind := .jump26, target := .sym sym false, addend := 0 })
    (hnp : isInRelaxablePair atom off = false)
    (hw : Arm64.word32OfBytesLE atom.bytes off = 0x14000000#32)
    (hdef : pl.isUndefWeakTarget (.sym sym false) = false)
    (hnoven : pl.veneerAt atom.id off = none) :
    let base := pl.atomAddr atom.id
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt base slice)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid rb -∗ wpStop prog stop tid E (pl.symAddr sym))) ⊢
      wpStop prog stop tid E (base + BitVec.ofNat 64 off) := by
  dsimp only
  obtain ⟨_, hlen_eq, _, hbound, _⟩ := codeAtomRealizesSlice_bounds hreal
  obtain ⟨hoff4, hfit, hsingle, _⟩ := codeAtomRealizesSlice_singleReloc hreal hrel hnp
  simp only [singleRelocRealizesWord, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hdef, Bool.false_eq_true, ↓reduceIte,
    hnoven, Option.getD_none, hw, Bool.and_eq_true, beq_iff_eq] at hsingle
  have hal : (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    have := BitVec.toNat_add (pl.atomAddr atom.id) (BitVec.ofNat 64 off)
    have : (BitVec.ofNat 64 off).toNat % 4 = 0 := by rw [BitVec.toNat_ofNat]; omega
    omega
  obtain ⟨inst, hdec, hev⟩ := decode_branchWord_b_eval (w := 0x14000000#32) (rb := rb)
    (by decide) ((branchInRangeBV_iff _ _).mp hsingle.1)
  have heval : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (Arm64.word32OfBytesLE slice off) rb = some (pl.symAddr sym, rb) := by
    dsimp only [evalPureWord?]; rw [hsingle.2, hdec]
    have hp : isPureRegInstr inst = true := by
      have hd := decode_branchWord_b (w := 0x14000000#32) (by decide) ((branchInRangeBV_iff _ _).mp hsingle.1)
      rw [hdec] at hd; cases hd; rfl
    simp only [hp, ↓reduceIte]; exact hev
  have hlen_le64 : slice.length ≤ 2 ^ 64 := by
    have h48 : (2 ^ 48 : Nat) ≤ 2 ^ 64 := by decide
    omega
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, hK⟩⟩⟩
  mt_apply (entails_cut (codeWord_of_fragCodeAt_word32 (off := off) (by omega) hlen_le64))
  mt_splitl []; · mt_exact hCode
  mt_intro #hW
  mt_apply (wpStop_pure_step hal heval); mt_frame

/-! ## 2. Byte-Copy Loop Helper for `c_main` (`+0xac .. +0xb8`) -/

/-- Exact 4-instruction copy loop in `c_main`:
    `ldrb w12, [x9], #1; subs x11, x11, #1; strb w12, [x10], #1; b.ne -0xc`. -/
@[expose] public def copyLoopWords : List (BitVec 32) :=
  [ 0x3840152c#32, 0xf100056b#32, 0x3800154c#32, 0x54ffffa1#32 ]

public theorem copy_loop_spec {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {loopPc src dst : BitVec 64} {dq : DFrac}
    (srcBs dstBs : List (BitVec 8)) (rb : MachineRegs) (r : ExclRes)
    (halign : loopPc.toNat % 4 = 0)
    (hne : srcBs ≠ []) (hlen_eq : srcBs.length = dstBs.length)
    (hlen_lt : srcBs.length < 2 ^ 64)
    (hx9 : rb.x9 = src) (hx10 : rb.x10 = dst) (hx11 : rb.x11 = BitVec.ofNat 64 srcBs.length) :
    iprop(codeWords (Extra := Extra) loopPc copyLoopWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsToBytes src dq srcBs ∗ ptsToBytes dst (.own 1) dstBs ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x8 = rb.x8⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗
            ptsToBytes src dq srcBs -∗ ptsToBytes dst (.own 1) srcBs -∗
            wpStop prog stop tid E (loopPc + 16#64))) ⊢
      wpStop prog stop tid E loopPc := by
  induction srcBs generalizing dstBs src dst rb r with
  | nil => exact absurd rfl hne
  | cons sb srest ih =>
    cases dstBs with
    | nil => simp at hlen_eq
    | cons db drest =>
      have hlen_rest : srest.length = drest.length := by simp at hlen_eq; omega
      have hsrc_split : ptsToBytes (Extra := Extra) src dq (sb :: srest) =
          iprop(ptsToBytes src dq [sb] ∗ ptsToBytes (src + 1#64) dq srest) := by
        simpa using ptsToBytes_append (Extra := Extra) src dq [sb] srest (by simp at hlen_lt ⊢; omega)
      have hdst_split : ptsToBytes (Extra := Extra) dst (.own 1) (db :: drest) =
          iprop(ptsToBytes dst (.own 1) [db] ∗ ptsToBytes (dst + 1#64) (.own 1) drest) := by
        simpa using ptsToBytes_append (Extra := Extra) dst (.own 1) [db] drest (by simp at hlen_lt ⊢; omega)
      have hdst_join : ptsToBytes (Extra := Extra) dst (.own 1) (sb :: srest) =
          iprop(ptsToBytes dst (.own 1) [sb] ∗ ptsToBytes (dst + 1#64) (.own 1) srest) := by
        simpa using ptsToBytes_append (Extra := Extra) dst (.own 1) [sb] srest (by simp at hlen_lt ⊢; omega)
      mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hS, ⟨hD, hK⟩⟩⟩⟩⟩⟩
      mt_apply (entails_cut (hsrc_split ▸ .rfl : ptsToBytes (Extra := Extra) src dq (sb :: srest) ⊢ iprop(ptsToBytes src dq [sb] ∗ ptsToBytes (src + 1#64) dq srest)))
      mt_splitl [hS]; · mt_exact hS
      mt_intro hSp; mt_cases hSp as ⟨hS0, hSR⟩
      mt_apply (entails_cut (hdst_split ▸ .rfl : ptsToBytes (Extra := Extra) dst (.own 1) (db :: drest) ⊢ iprop(ptsToBytes dst (.own 1) [db] ∗ ptsToBytes (dst + 1#64) (.own 1) drest)))
      mt_splitl [hD]; · mt_exact hD
      mt_intro hDp; mt_cases hDp as ⟨hD0, hDR⟩
      mt_apply (wpStop_ldrb_postIdx (pc := loopPc) (ea := src) (off := 1#64)
        (word := 0x3840152c#32) (b := sb) (rn := .x9) (rt := .x12) (dq := dq) (rb := rb)
        halign (by decide) (by decide) (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx9))
      mt_splitl []
      · mt_apply (codeWords_lookup (pc := loopPc) (ws := copyLoopWords) 0 rfl (by bv_omega)); mt_exact hCode
      mt_frame
      mt_intro hR hS0
      let rb1 : MachineRegs := (rb.writeReg64 .x9 (src + 1#64)).writeReg .W32 .x12 (sb.zeroExtend 64)
      have hrb1_x11 : rb1.x11 = BitVec.ofNat 64 (srest.length + 1) := by
        simp only [rb1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
        simpa using hx11
      have hrb1_x10 : rb1.x10 = dst := by
        simp only [rb1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
        exact hx10
      have hrb1_x12 : rb1.x12 = sb.zeroExtend 64 := by
        simp [rb1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
      have hsub_val : BitVec.ofNat 64 (srest.length + 1) - 1#64 = BitVec.ofNat 64 srest.length := by
        bv_omega
      have hz_flag : (AtomSep.subPState (BitVec.ofNat 64 (srest.length + 1)) 1#64).z = decide (srest.length = 0) := by
        rw [AtomSep.subPState_z]
        by_cases h0 : srest.length = 0
        · rw [h0]; decide
        · have hne1 : BitVec.ofNat 64 (srest.length + 1) ≠ 1#64 := fun heq => by
            have := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat] at this
            have hlt : srest.length + 1 < 2 ^ 64 := by simp at hlen_lt; omega
            rw [Nat.mod_eq_of_lt hlt] at this
            omega
          simp [beq_false_of_ne hne1, h0]
      let rb2 : MachineRegs :=
        { rb1 with x11 := BitVec.ofNat 64 srest.length,
                   pstate := AtomSep.subPState (BitVec.ofNat 64 (srest.length + 1)) 1#64 }
      have hev1 : evalPureWord? (loopPc + 4#64) 0xf100056b#32 rb1 = some (loopPc + 8#64, rb2) := by
        dsimp only [evalPureWord?]
        rw [show Arm64.decode 0xf100056b#32 = some (.addSubImm .W64 .SUBS .x11 .x11 1#12 false) by decide]
        simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure,
          AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, Bool.false_eq_true,
          MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
          MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
          MachineRegs.setPState,
          show (11#5 : BitVec 5).toNat = 11 from rfl,
          hrb1_x11, show (1#12 : BitVec 12).zeroExtend 64 = 1#64 from rfl, hsub_val,
          show loopPc + 4#64 + 4#64 = loopPc + 8#64 by bv_omega, rb2]
      mt_apply (wpStop_pure_step (mod4_add halign (by decide)) hev1)
      mt_splitl []
      · mt_apply (codeWords_lookup (pc := loopPc) (ws := copyLoopWords) 1 rfl (by bv_omega)); mt_exact hCode
      mt_frame; mt_intro hR
      mt_apply (wpStop_strb_postIdx (pc := loopPc + 8#64) (ea := dst) (off := 1#64)
        (word := 0x3800154c#32) (old := db) (rn := .x10) (rt := .x12) (rb := rb2) (r := r)
        (mod4_add halign (by decide)) (by decide) (by decide)
        (by simpa [rb2, MachineRegs.readReg64, MachineRegs.readGpr] using hrb1_x10))
      mt_splitl []
      · mt_apply (codeWords_lookup (pc := loopPc) (ws := copyLoopWords) 2 rfl (by bv_omega)); mt_exact hCode
      mt_frame; mt_intro hR hEx hD0
      have htrunc : (rb2.readReg64 .x12).truncate 8 = sb := by
        change (rb1.x12).truncate 8 = sb
        rw [hrb1_x12]; bv_omega
      rw [htrunc, show loopPc + 8#64 + 4#64 = loopPc + 12#64 by bv_omega]
      let rb3 : MachineRegs := rb2.writeReg64 .x10 (dst + 1#64)
      have hpcr_step : PreservesCalleeRegs rb rb3 := by
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hx8_step : rb3.x8 = rb.x8 := rfl
      cases srest with
      | nil =>
        cases drest with
        | cons _ _ => simp at hlen_rest
        | nil =>
          have hz3 : rb3.pstate.z = true := by simp [rb3, rb2, MachineRegs.writeReg64, MachineRegs.writeGpr]
          have hev3 : evalPureWord? (loopPc + 12#64) 0x54ffffa1#32 rb3 = some (loopPc + 16#64, rb3) := by
            dsimp only [evalPureWord?]
            rw [show Arm64.decode 0x54ffffa1#32 = some (.bCond .NE (-12#64)) by decide]
            simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, Arm64.ConditionHolds,
              hz3, Bool.not_true, Bool.false_eq_true,
              show loopPc + 12#64 + 4#64 = loopPc + 16#64 by bv_omega]
          mt_apply (wpStop_pure_step (mod4_add halign (by decide)) hev3)
          mt_splitl []
          · mt_apply (codeWords_lookup (pc := loopPc) (ws := copyLoopWords) 3 rfl (by bv_omega)); mt_exact hCode
          mt_frame; mt_intro hR
          mt_apply (entails_cut (show iprop(ptsToBytes (Extra := Extra) src dq [sb] ∗ ptsToBytes (src + 1#64) dq []) ⊢ ptsToBytes src dq [sb] by rw [← hsrc_split]))
          mt_splitl [hS0, hSR]; · mt_splitl [hS0]; · mt_exact hS0
                                  mt_exact hSR
          mt_intro hSfull
          mt_apply (entails_cut (show iprop(ptsToBytes (Extra := Extra) dst (.own 1) [sb] ∗ ptsToBytes (dst + 1#64) (.own 1) []) ⊢ ptsToBytes dst (.own 1) [sb] by rw [← hdst_join]))
          mt_splitl [hD0, hDR]; · mt_splitl [hD0]; · mt_exact hD0
                                  mt_exact hDR
          mt_intro hDfull
          mt_apply (intro_pure_hyp (Extra := Extra) (⟨hpcr_step, hx8_step⟩ : PreservesCalleeRegs rb rb3 ∧ rb3.x8 = rb.x8))
          mt_intro hP
          mt_specialize hK with %rb3 hP hR hEx hSfull hDfull
          mt_exact hK
      | cons sb' srest' =>
        have hz3 : rb3.pstate.z = false := by simpa [rb3, rb2, MachineRegs.writeReg64, MachineRegs.writeGpr] using hz_flag
        have hev3 : evalPureWord? (loopPc + 12#64) 0x54ffffa1#32 rb3 = some (loopPc, rb3) := by
          dsimp only [evalPureWord?]
          rw [show Arm64.decode 0x54ffffa1#32 = some (.bCond .NE (-12#64)) by decide]
          simp only [isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, Arm64.ConditionHolds,
            hz3, Bool.not_false,
            show loopPc + 12#64 + (-12#64) = loopPc by bv_omega]
        mt_apply (wpStop_pure_step (mod4_add halign (by decide)) hev3)
        mt_splitl []
        · mt_apply (codeWords_lookup (pc := loopPc) (ws := copyLoopWords) 3 rfl (by bv_omega)); mt_exact hCode
        mt_frame; mt_intro hR
        mt_apply (ih (src := src + 1#64) (dst := dst + 1#64) drest rb3 none (by simp) hlen_rest
          (by simp only [List.length_cons] at hlen_lt ⊢; omega)
          (by simp [rb3, rb2, rb1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr])
          (by simp [rb3, MachineRegs.writeReg64, MachineRegs.writeGpr])
          (by simp [rb3, rb2, MachineRegs.writeReg64, MachineRegs.writeGpr]))
        mt_splitl []; · mt_exact hCode
        mt_splitl []; · mt_exact hEr
        mt_splitl [hR]; · mt_exact hR
        mt_splitl [hEx]; · mt_exact hEx
        mt_splitl [hSR]; · mt_exact hSR
        mt_splitl [hDR]; · mt_exact hDR
        mt_intro %rb' %hp hR' hEx' hSR' hDR'
        mt_apply (entails_cut (show iprop(ptsToBytes (Extra := Extra) src dq [sb] ∗ ptsToBytes (src + 1#64) dq (sb' :: srest')) ⊢ ptsToBytes src dq (sb :: sb' :: srest') by rw [← hsrc_split]))
        mt_splitl [hS0, hSR']; · mt_splitl [hS0]; · mt_exact hS0
                                 mt_exact hSR'
        mt_intro hSfull
        mt_apply (entails_cut (show iprop(ptsToBytes (Extra := Extra) dst (.own 1) [sb] ∗ ptsToBytes (dst + 1#64) (.own 1) (sb' :: srest')) ⊢ ptsToBytes dst (.own 1) (sb :: sb' :: srest') by rw [← hdst_join]))
        mt_splitl [hD0, hDR']; · mt_splitl [hD0]; · mt_exact hD0
                                 mt_exact hDR'
        mt_intro hDfull
        mt_apply (intro_pure_hyp (Extra := Extra) (⟨PreservesCalleeRegs.trans hpcr_step hp.1, hp.2.trans hx8_step⟩ : PreservesCalleeRegs rb rb' ∧ rb'.x8 = rb.x8))
        mt_intro hP
        mt_specialize hK with %rb' hP hR' hEx' hSfull hDfull
        mt_exact hK

end CaseStudies.MiniThreadRT.Proofs.Programs.GoroutinePipe
