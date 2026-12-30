/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Logic.ABI
public import ProofLib.Arm64.ABI.V2.FnSpecAt
public import ProofLib.Arm64.Core.ObjUnit
import ProofLib.Arm64.Core.MtWorldBridge
import ProofLib.Core.ModelCore
import ProofLib.Arm64.Core.Model
import ProofLib.Arm64.Effects.SubroutineCt
import ProofLib.Arm64.Effects.SubroutineCtAlloc
import ProofLib.Arm64.BV.EvalPure
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Zero-Reproof Sequential-to-Concurrent Bridge (`ProofLib.Arm64.Concurrent.Lib.SeqLift`)

- **Layer / Role**: Untrusted AArch64 concurrency library (`Role::Proof`, 0 TCB).
- **Purpose**: Lifts existing sequential `AtomSep.Reaches`, `AtomSep.AbiCallOk`, and V2/V5
  `AtomSep.ABI.V2.FnSpecAt` proofs directly into `{Extra}`-polymorphic `MtWpUnified`
  (`twpStop` / `wpModeStop` / `wpStop`) at arbitrary mask `E`, supporting mutable exclusive
  read-write buffers, scratch stack frames (`StackBelow`), persistent code/rodata atoms
  (`CodeAtomLoaded`), and shared fractional (`DFrac.own q`, `q < 1`) or discarded read-only
  buffers (returned with their exact original `DFrac` intact):
  1. **Decidable pure-sequential code check**: `isPureSeqInstr`, `codeWordIsPureSeq`,
     `codeBytesIsPureSeq`, `codeWordsIsPureSeq`, `codeAtomIsPureSeq`, and `CodeIsPureSeq`
     (dischargeable via `by decide` on small atoms, or `by decide +kernel` on 20+ insn atoms
     while remaining strictly standard-axiom clean).
  2. **Minimal-state locality & exclusive-monitor preservation**: `execInstPure` memory-locality
     simulation over disjoint `(rwDom, roDom)` plus unconditional `exclMon_step_execThreadPure`
     and `exclMon_step_any_mtStep` (clearing Slot-13 `exclMonAt tid r` to `exclMonAt tid none`
     across any single-thread `MtStep`).
  3. **Core ground lifts with arbitrary Iris frame `{F : MtIPropFor Extra}`**:
     `reaches_ground_to_twpStop`, `reaches_ground_to_wpModeStop`, `reaches_ground_to_wpStop`,
     `abiCallOk_ground_to_wpModeStop`, `mtWpU_bl_abiCallOk_ground`, `mtWpU_bl_abiCallOk_wand`,
     `fnSpecAt_ground_to_wpModeStop`, `mtWpU_bl_fnSpecAt_ground`, and `mtWpU_bl_fnSpecAt_wand`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace ProofLib.Arm64.Concurrent.Lib

open _root_.Arm64 _root_.Arm64.Process AsmCore
open AtomSep.MtIris
open AtomSep (DiscreteVal MachineRegs MachineFrag MachineRelProp UserVaMapped
  fragRegs fragCodeAt fragPtsTo fragPtsToUninit fragTpidr
  SepProp GroundCell GroundHeap GroundHoldsExact GroundHoldsAt SepNoStop
  Reaches AbiCallOk AbiSpec AbiFlavor CalleeSavedPreservedFor StackBelow
  addrRangeDom memPool ptsTo ptsToUninit codeAt regsOwn)
open AtomSep.ObjLink (CodeAtom ObjDataAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded
  codeAtomRealizesSlice)
open AtomSep.ABI.V2 (CallSpec FnSpecAt fnSpecAt_iff_abiCallOk)
open Iris Iris.OFE Iris.ORA Iris.UORA Iris.BI Iris.View

scoped macro_rules
  | `(iprop($t)) => do
    let matchNode (s : Lean.Syntax) : Option (Lean.MacroM Lean.Term) :=
      match s with
      | .node _ ``AtomSep.atomSepConj #[p, _, q] => some `(Iris.BI.BIBase.sep iprop($(⟨p⟩)) iprop($(⟨q⟩)))
      | .node _ ``AtomSep.atomSepImp #[p, _, q] => some `(Iris.BI.BIBase.wand iprop($(⟨p⟩)) iprop($(⟨q⟩)))
      | .node _ ``AtomSep.atomSepPure #[_, φ, _] => some `(Iris.BI.BIBase.pure $(⟨φ⟩))
      | .node _ ``AtomSep.atomSepPers #[_, p] => some `(Iris.BI.BIBase.intuitionistically iprop($(⟨p⟩)))
      | .node _ ``AtomSep.atomSepBupd #[_, p] => some `(Iris.BUpd.bupd iprop($(⟨p⟩)))
      | _ => none
    match t.raw with
    | .node _ `choice args =>
      for arg in args do
        if let some m := matchNode arg then return ← m
      Lean.Macro.throwUnsupported
    | s =>
      if let some m := matchNode s then return ← m
      Lean.Macro.throwUnsupported

private theorem uPred_eq_of_equiv_u {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by
  cases P; cases Q
  congr 1
  funext n x
  exact propext ⟨h.mp n x, h.mpr n x⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc _ _ _ := uPred_eq_of_equiv_u sep_assoc

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm _ _ := uPred_eq_of_equiv_u sep_comm

private theorem entails_of_eq_u {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P = Q) : Iris.BI.Entails P Q := by
  rw [h]

/-! ## 1. Decidable Pure-Sequential Code Classification -/

/-- Whether an AArch64 instruction is pure sequential for minimal-state locality lifting:
    excludes `SVC #0`, LL/SC exclusives (`LDXR`/`LDXP`/`STXR`/`STXP`), `MSR TPIDR_EL0`,
    `MSR FPCR`, `MRS`/`MSR DIT`, SVE, and multi-structure AdvSIMD lane-interleave loads/stores.
    Covers all standard ARMv8-A GPR, branch, scalar/pair/LSE/SIMD load/store, `DC ZVA`, barrier,
    `MRS TPIDR_EL0`, FP, AdvSIMD, and Crypto instructions emitted for C/Rust code. -/
@[expose] def isPureSeqInstr : Instr → Bool
  | .system false 0#16 => false
  | .ldxr .. | .ldxp .. | .stxr .. | .stxp .. => false
  | .sysReg false 0x5e82#15 _ => false
  | .sysReg false 0x5a20#15 _ => false
  | .sysReg _ 0x5a15#15 _ => false
  | .msrDitImm _ => false
  | .sve _ => false
  | .st1SinglePost .. | .simdLdSt1Single .. | .simdLdStSingle ..
  | .simdLdSt1Multi .. | .simdLdStMulti ..
  | .simdLd1r .. | .simdLd2r .. | .simdLd3r .. | .simdLd4r .. => false
  | _ => true

private theorem isPureSeqInstr_isDetPure {inst : Instr} (hpure : isPureSeqInstr inst = true) :
    inst.isDetPure = true := by
  cases inst with
  | sve _ => simp [isPureSeqInstr] at hpure
  | sysReg isRead sysreg _ =>
    cases isRead with
    | true => rfl
    | false =>
      by_cases h : sysreg = 0x5a20#15
      · subst h; simp [isPureSeqInstr] at hpure
      · simp [Instr.isDetPure, h]
  | _ => rfl

private theorem isPureSeqInstr_isMovprfx {inst : Instr} (hpure : isPureSeqInstr inst = true) :
    inst.isMovprfx = false := by
  cases inst with
  | sve _ => simp [isPureSeqInstr] at hpure
  | _ => rfl

/-- Computable check that a 32-bit word is either undecodable (cannot execute in `Step.exec`)
    or decodes to a pure-sequential AArch64 instruction. -/
@[expose] def codeWordIsPureSeq (w : BitVec 32) : Bool :=
  match Arm64.decode w with
  | some inst => isPureSeqInstr inst
  | none => true

/-- Computable check that every 4-byte little-endian word in `bs` satisfies `codeWordIsPureSeq`. -/
@[expose] def codeBytesIsPureSeq : List (BitVec 8) → Bool
  | b0 :: b1 :: b2 :: b3 :: rest =>
    codeWordIsPureSeq (((b3 ++ b2) ++ b1) ++ b0) && codeBytesIsPureSeq rest
  | [] => true
  | _ => false

/-- Computable check that every instruction word in `ws` satisfies `codeWordIsPureSeq`. -/
@[expose] def codeWordsIsPureSeq (ws : List (BitVec 32)) : Bool :=
  ws.all codeWordIsPureSeq

/-- Computable check for a relocation-free `CodeAtom` (`atom.relocs = []`), dischargeable
    via `by decide` (or `by decide +kernel` for larger 20+ instruction atoms where `by decide`
    hits max recursion depth; both stay standard-axiom clean). For relocated atoms, use
    `codeBytesIsPureSeq slice = true` on the concrete linked slice. -/
@[expose] def codeAtomIsPureSeq (atom : CodeAtom) : Bool :=
  atom.relocs.isEmpty && (atom.bytes.length % 4 == 0) &&
    (atom.align % 4 == 0 || decide (atom.align ≤ 4)) &&
    codeBytesIsPureSeq atom.bytes

/-- Semantic predicate: every instruction fetched from `codeDom` in `m` is pure sequential. -/
@[expose] def CodeIsPureSeq (m : Memory) (codeDom : BitVec 64 → Bool) : Prop :=
  ∀ pc inst,
    codeDom pc = true →
    Program.pureMem.fetchMem m pc = some inst →
    isPureSeqInstr inst = true

theorem codeIsPureSeq_union {m : Memory} {d1 d2 : BitVec 64 → Bool}
    (h1 : CodeIsPureSeq m d1) (h2 : CodeIsPureSeq m d2) :
    CodeIsPureSeq m (fun a => d1 a || d2 a) := by
  intro pc inst hd hfetch
  rcases Bool.or_eq_true_iff.mp hd with hd1 | hd2
  · exact h1 pc inst hd1 hfetch
  · exact h2 pc inst hd2 hfetch

private theorem codeBytesIsPureSeq_word_at :
    ∀ (bs : List (BitVec 8)) (k : Nat) (hk : 4 * k + 3 < bs.length),
      codeBytesIsPureSeq bs = true →
      codeWordIsPureSeq
        (((bs[4 * k + 3] ++ bs[4 * k + 2]) ++ bs[4 * k + 1]) ++ bs[4 * k]) = true
  | [], _, hk, _ => by simp at hk
  | [_], _, _, hp => by simp [codeBytesIsPureSeq] at hp
  | [_, _], _, _, hp => by simp [codeBytesIsPureSeq] at hp
  | [_, _, _], _, _, hp => by simp [codeBytesIsPureSeq] at hp
  | b0 :: b1 :: b2 :: b3 :: rest, 0, _, hp => by
    simp only [codeBytesIsPureSeq, Bool.and_eq_true] at hp
    exact hp.1
  | b0 :: b1 :: b2 :: b3 :: rest, k' + 1, hk, hp => by
    simp only [codeBytesIsPureSeq, Bool.and_eq_true] at hp
    have hk' : 4 * k' + 3 < rest.length := by simp at hk; omega
    have hih := codeBytesIsPureSeq_word_at rest k' hk' hp.2
    have h0 : (b0 :: b1 :: b2 :: b3 :: rest)[4 * (k' + 1)] = rest[4 * k'] := by
      have : 4 * (k' + 1) = 4 * k' + 4 := by omega
      simp [this]
    have h1 : (b0 :: b1 :: b2 :: b3 :: rest)[4 * (k' + 1) + 1] = rest[4 * k' + 1] := by
      have : 4 * (k' + 1) + 1 = 4 * k' + 1 + 4 := by omega
      simp [this]
    have h2 : (b0 :: b1 :: b2 :: b3 :: rest)[4 * (k' + 1) + 2] = rest[4 * k' + 2] := by
      have : 4 * (k' + 1) + 2 = 4 * k' + 2 + 4 := by omega
      simp [this]
    have h3 : (b0 :: b1 :: b2 :: b3 :: rest)[4 * (k' + 1) + 3] = rest[4 * k' + 3] := by
      have : 4 * (k' + 1) + 3 = 4 * k' + 3 + 4 := by omega
      simp [this]
    rw [h0, h1, h2, h3]
    exact hih

private theorem addrRangeDom_iff {addr a : BitVec 64} {len : Nat} :
    addrRangeDom addr len a = true ↔ (a - addr).toNat < len := by
  simp [addrRangeDom]

theorem codeIsPureSeq_of_codeBytes {m : Memory} {base : BitVec 64} {bs : List (BitVec 8)}
    (halign : base.toNat % 4 = 0)
    (hlen4 : bs.length % 4 = 0)
    (hpure : codeBytesIsPureSeq bs = true)
    (hread : ∀ (i : Nat) (hi : i < bs.length), m.read8 (base + BitVec.ofNat 64 i) = bs[i]'hi) :
    CodeIsPureSeq m (addrRangeDom base bs.length) := by
  intro pc inst hdom hfetch
  have hoff_lt : (pc - base).toNat < bs.length := addrRangeDom_iff.mp hdom
  unfold CpuProgram.fetchMem at hfetch
  by_cases hpc4 : pc.toNat % 4 ≠ 0
  · simp [hpc4] at hfetch
  · simp only [hpc4, ↓reduceIte] at hfetch
    have hpc4_eq : pc.toNat % 4 = 0 := Classical.not_not.mp hpc4
    by_cases hex : (!m.canExec pc 4) = true
    · simp [hex] at hfetch
    · simp only [hex, Bool.false_eq_true, ↓reduceIte] at hfetch
      have hoff4 : (pc - base).toNat % 4 = 0 := by
        have hsub : (pc - base).toNat = (pc.toNat + (2 ^ 64 - base.toNat)) % 2 ^ 64 := by
          rw [BitVec.toNat_sub]; omega
        have h2 : 4 ∣ 2 ^ 64 := by decide
        have hbmod : (2 ^ 64 - base.toNat) % 4 = 0 := by
          have hb := base.isLt; omega
        rw [hsub, Nat.mod_mod_of_dvd _ h2, Nat.add_mod, hpc4_eq, hbmod]
      let k := (pc - base).toNat / 4
      have hk_eq : 4 * k = (pc - base).toNat := by omega
      have hk3 : 4 * k + 3 < bs.length := by omega
      have hpc_eq : ∀ j : Nat, pc + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (4 * k + j) := by
        intro j
        have h1 : base + BitVec.ofNat 64 (4 * k) = pc := by
          rw [hk_eq, BitVec.ofNat_toNat]
          bv_omega
        rw [← h1, BitVec.ofNat_add, BitVec.add_assoc]
      have hr : ∀ (j : Nat) (hj : 4 * k + j < bs.length),
          m.read8 (pc + BitVec.ofNat 64 j) = bs[4 * k + j]'hj := by
        intro j hj
        rw [hpc_eq j]
        exact hread (4 * k + j) hj
      have hw : m.read32 pc =
          (((bs[4 * k + 3] ++ bs[4 * k + 2]) ++ bs[4 * k + 1]) ++ bs[4 * k]) := by
        unfold Mem.read32
        have h0 : m.read8 (pc + 0#64) = bs[4 * k] := by simpa using hr 0 (by omega)
        have h1 : m.read8 (pc + 1#64) = bs[4 * k + 1] := hr 1 (by omega)
        have h2 : m.read8 (pc + 2#64) = bs[4 * k + 2] := hr 2 (by omega)
        have h3 : m.read8 (pc + 3#64) = bs[4 * k + 3] := hr 3 (by omega)
        rw [h0, h1, h2, h3]
      have hcw := codeBytesIsPureSeq_word_at bs k hk3 hpure
      unfold codeWordIsPureSeq at hcw
      rw [← hw, hfetch] at hcw
      exact hcw

private theorem leBytes32_word32OfBytesLE_cons (b0 b1 b2 b3 : BitVec 8) (r : List (BitVec 8)) :
    AsmCore.leBytes32 (Arm64.word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: r) 0) = [b0, b1, b2, b3] := by
  simp only [Arm64.word32OfBytesLE, AsmCore.leBytes32, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  have h0 : ((((b3 ++ b2) ++ b1) ++ b0).extractLsb' 0 8) = b0 := by
    ext i hi
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append, Nat.zero_add, hi, ↓reduceIte,
      BitVec.getLsbD_eq_getElem]
  have h1 : ((((b3 ++ b2) ++ b1) ++ b0).extractLsb' 8 8) = b1 := by
    ext i hi
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append,
      show ¬(8 + i < 8) by omega, show 8 + i - 8 < 8 by omega, ↓reduceIte]
    rw [BitVec.getLsbD_eq_getElem (by omega)]; congr 1; omega
  have h2 : ((((b3 ++ b2) ++ b1) ++ b0).extractLsb' 16 8) = b2 := by
    ext i hi
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append,
      show ¬(16 + i < 8) by omega, show ¬(16 + i - 8 < 8) by omega,
      show 16 + i - 8 - 8 < 8 by omega, ↓reduceIte]
    rw [BitVec.getLsbD_eq_getElem (by omega)]; congr 1; omega
  have h3 : ((((b3 ++ b2) ++ b1) ++ b0).extractLsb' 24 8) = b3 := by
    ext i hi
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append,
      show ¬(24 + i < 8) by omega, show ¬(24 + i - 8 < 8) by omega,
      show ¬(24 + i - 8 - 8 < 8) by omega, ↓reduceIte]
    rw [BitVec.getLsbD_eq_getElem (by omega)]; congr 1; omega
  simp [h0, h1, h2, h3]

private theorem codeAtomRealizesWords_noRelocs {atom : CodeAtom} {pl : LinkPlacement}
    {base : BitVec 64} (hno : atom.relocs = []) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      atomRest.length = 4 * n →
      sliceRest.length = 4 * n →
      AtomSep.ObjLink.codeAtomRealizesWords atom pl base n off atomRest sliceRest = true →
      sliceRest = atomRest
  | 0, _, atomRest, sliceRest, ha, hs, _ => by
    cases atomRest with
    | nil => cases sliceRest with | nil => rfl | cons _ _ => simp at hs
    | cons _ _ => simp at ha
  | 1, _, atomRest, sliceRest, ha, hs, hreal => by
    match atomRest, sliceRest with
    | [a0, a1, a2, a3], [s0, s1, s2, s3] =>
      simp only [AtomSep.ObjLink.codeAtomRealizesWords, hno, AtomSep.ObjLink.relocSiteAt,
        List.find?_nil, beq_iff_eq] at hreal
      have hbytes := congrArg AsmCore.leBytes32 hreal
      rw [leBytes32_word32OfBytesLE_cons, leBytes32_word32OfBytesLE_cons] at hbytes
      exact hbytes
    | a0 :: a1 :: a2 :: a3 :: _ :: _, _ => simp at ha
    | _, s0 :: s1 :: s2 :: s3 :: _ :: _ => simp at hs
    | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => simp at ha; try omega
    | _, [] | _, [_] | _, [_, _] | _, [_, _, _] => simp at hs; try omega
  | k' + 2, off, atomRest, sliceRest, ha, hs, hreal => by
    match atomRest, sliceRest with
    | a0 :: a1 :: a2 :: a3 :: ar, s0 :: s1 :: s2 :: s3 :: sr =>
      simp only [AtomSep.ObjLink.codeAtomRealizesWords,
        AtomSep.ObjLink.relaxableAdrpAddAt, AtomSep.ObjLink.relaxableGotPairAt,
        AtomSep.ObjLink.relaxableTlsIePairAt,
        hno, AtomSep.ObjLink.relocSiteAt, List.find?_nil, Bool.and_eq_true, beq_iff_eq] at hreal
      rcases hreal with ⟨hw, hrest⟩
      have hbytes := congrArg AsmCore.leBytes32 hw
      rw [leBytes32_word32OfBytesLE_cons, leBytes32_word32OfBytesLE_cons] at hbytes
      simp only [List.cons.injEq, and_true] at hbytes
      rcases hbytes with ⟨h0, h1, h2, h3⟩
      have hih := codeAtomRealizesWords_noRelocs hno (k' + 1) (off + 4) ar sr
        (by simp at ha; omega) (by simp at hs; omega) hrest
      rw [h0, h1, h2, h3, hih]
    | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => simp at ha; try omega
    | _, [] | _, [_] | _, [_, _] | _, [_, _, _] => simp at hs; try omega

theorem codeAtomRealizesSlice_eq_bytes_of_noRelocs {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} (hno : atom.relocs = [])
    (hreal : codeAtomRealizesSlice atom pl slice = true) :
    slice = atom.bytes := by
  unfold codeAtomRealizesSlice at hreal
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal
  rcases hreal with ⟨⟨⟨⟨⟨hmod4, hlen⟩, _⟩, _⟩, _⟩, hwords⟩
  exact codeAtomRealizesWords_noRelocs hno (atom.bytes.length / 4) 0 atom.bytes slice
    (by omega) (by omega) hwords

theorem codeIsPureSeq_of_codeAtom {m : Memory} {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (hpure : codeAtomIsPureSeq atom = true)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hread : ∀ (i : Nat) (hi : i < slice.length),
      m.read8 (pl.atomAddr atom.id + BitVec.ofNat 64 i) = slice[i]'hi) :
    CodeIsPureSeq m (addrRangeDom (pl.atomAddr atom.id) slice.length) := by
  unfold codeAtomIsPureSeq at hpure
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hpure
  rcases hpure with ⟨⟨⟨hno_b, hmod4⟩, halign_ok⟩, hbytes_pure⟩
  have hno : atom.relocs = [] := List.isEmpty_iff.mp hno_b
  have hslice_eq : slice = atom.bytes := codeAtomRealizesSlice_eq_bytes_of_noRelocs hno hreal
  unfold codeAtomRealizesSlice at hreal
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal
  rcases hreal with ⟨⟨⟨⟨⟨_, _⟩, halign_max⟩, _⟩, _⟩, _⟩
  have halign4 : (pl.atomAddr atom.id).toNat % 4 = 0 := by
    by_cases hge : 4 ≤ atom.align
    · have hmax : Nat.max atom.align 4 = atom.align := Nat.max_eq_left hge
      rw [hmax] at halign_max
      rcases halign_ok with h4div | hle4
      · exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h4div)
          (Nat.dvd_of_mod_eq_zero halign_max))
      · have : atom.align = 4 := by omega
        rwa [this] at halign_max
    · have hmax : Nat.max atom.align 4 = 4 := Nat.max_eq_right (by omega)
      rw [hmax] at halign_max; exact halign_max
  exact codeIsPureSeq_of_codeBytes halign4 (by rw [hslice_eq]; exact hmod4)
    (by rw [hslice_eq]; exact hbytes_pure) hread

theorem codeBytesIsPureSeq_wordsToBytes {ws : List (BitVec 32)}
    (h : codeWordsIsPureSeq ws = true) :
    codeBytesIsPureSeq (wordsToBytes ws) = true := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [codeWordsIsPureSeq, List.all_cons, Bool.and_eq_true] at h
    simp only [wordsToBytes, List.flatMap_cons, AsmCore.leBytes32, List.cons_append, List.nil_append,
      codeBytesIsPureSeq, Bool.and_eq_true]
    have hw : (((w.extractLsb' 24 8 ++ w.extractLsb' 16 8) ++ w.extractLsb' 8 8) ++
        w.extractLsb' 0 8) = w := by
      ext i hi
      simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
      repeat' split
      all_goals first | omega | (rw [BitVec.getLsbD_eq_getElem (by omega)]; congr 1; omega)
    rw [hw]
    exact ⟨h.1, ih h.2⟩

/-! ## 2. Minimal-State Locality Simulation (`MemLocalAgree`, `SameCpu`, `execInstPure_local_agree`) -/

private structure MemLocalAgree (rwDom roDom : BitVec 64 → Bool) (m_min m_real : Memory) : Prop where
  rw_agree : ∀ a, rwDom a = true →
    m_min.perm a = some Perm.rw ∧ m_min.isLazyFree a = false ∧
    m_real.perm a = some Perm.rw ∧ m_real.isLazyFree a = false ∧
    m_real.read8 a = m_min.read8 a
  ro_min_perm : ∀ a, rwDom a = false → roDom a = true →
    (m_min.perm a = some Perm.rx ∨ m_min.perm a = some Perm.ro) ∧ m_min.isLazyFree a = false
  ro_real : ∀ a, rwDom a = false → roDom a = true →
    m_real.read8 a = m_min.read8 a ∧
    m_real.isLazyFree a = false ∧
    (m_real.perm a).r = true ∧
    (m_min.perm a = some Perm.rx → m_real.perm a = some Perm.rx)
  out_none : ∀ a, rwDom a = false → roDom a = false → m_min.cells a = none

private theorem mem_metaReadable_iff_not_lazy (m : Memory) (a : BitVec 64) :
    m.metaReadable a = !m.isLazyFree a := by
  unfold Mem.metaReadable Mem.isLazyFree
  cases m.cells a with
  | none => rfl
  | some p =>
    rcases p with ⟨pv, _⟩
    cases pv with
    | none => rfl
    | some pv' => rcases pv' with ⟨_, lf⟩; cases lf <;> rfl

private theorem memLocalAgree_canRead {rwDom roDom : BitVec 64 → Bool} {m1 m2 : Memory}
    (hm : MemLocalAgree rwDom roDom m1 m2) {ea : BitVec 64} {n : Nat}
    (hcr : m1.canRead ea n = true) :
    m2.canRead ea n = true ∧
    ∀ (i : Nat), i < n → m2.read8 (ea + BitVec.ofNat 64 i) = m1.read8 (ea + BitVec.ofNat 64 i) := by
  induction n generalizing ea with
  | zero => exact ⟨rfl, fun _ hi => nomatch hi⟩
  | succ k ih =>
    unfold Mem.canRead Mem.allPerm Mem.allMetaReadable at hcr ⊢
    simp only [Bool.and_eq_true] at hcr ⊢
    rcases hcr with ⟨⟨hr0, hrt⟩, ⟨hmr0, hmrt⟩⟩
    have hih := ih (ea := ea + 1#64) (by simp only [Mem.canRead, Bool.and_eq_true]; exact ⟨hrt, hmrt⟩)
    rcases hih with ⟨h2cr, h2bytes⟩
    simp only [Mem.canRead, Bool.and_eq_true] at h2cr
    rcases h2cr with ⟨h2rt, h2mrt⟩
    have hcell0 : (m2.perm ea).r = true ∧ m2.metaReadable ea = true ∧ m2.read8 ea = m1.read8 ea := by
      cases hrw : rwDom ea with
      | true =>
        obtain ⟨_, _, hp2, hlf2, hr8⟩ := hm.rw_agree ea hrw
        exact ⟨by rw [hp2]; rfl, by rw [mem_metaReadable_iff_not_lazy, hlf2]; rfl, hr8⟩
      | false =>
        cases hro : roDom ea with
        | true =>
          obtain ⟨hr8, hnlf, hpr, _⟩ := hm.ro_real ea hrw hro
          exact ⟨hpr, by rw [mem_metaReadable_iff_not_lazy, hnlf]; rfl, hr8⟩
        | false =>
          have hnone := hm.out_none ea hrw hro
          have hp : m1.perm ea = none := by unfold Mem.perm; rw [hnone]
          rw [hp] at hr0; cases hr0
    refine ⟨⟨⟨hcell0.1, h2rt⟩, ⟨hcell0.2.1, h2mrt⟩⟩, fun i hi => ?_⟩
    cases i with
    | zero => simpa using hcell0.2.2
    | succ j =>
      have h := h2bytes j (by omega)
      have hadd : ea + BitVec.ofNat 64 (j + 1) = (ea + 1#64) + BitVec.ofNat 64 j := by bv_omega
      rw [hadd]; exact h

private theorem memLocalAgree_readSized {rwDom roDom : BitVec 64 → Bool} {m1 m2 : Memory}
    (hm : MemLocalAgree rwDom roDom m1 m2) {sz : MemWidth} {signed : Bool} {ea : BitVec 64}
    (hcr : m1.canRead ea sz.bytes = true) :
    m2.canRead ea sz.bytes = true ∧ m2.readSized sz signed ea = m1.readSized sz signed ea := by
  obtain ⟨h2, hb⟩ := memLocalAgree_canRead hm hcr
  refine ⟨h2, ?_⟩
  cases sz with
  | B8 =>
    have h0 := hb 0 (by decide)
    simp only [Mem.readSized]; simp only [BitVec.add_zero] at h0; rw [h0]
  | H16 =>
    have h0 := hb 0 (by decide); have h1 := hb 1 (by decide)
    simp only [Mem.readSized, Mem.read16]; rw [h0, h1]
  | W32 =>
    have h0 := hb 0 (by decide); have h1 := hb 1 (by decide)
    have h2 := hb 2 (by decide); have h3 := hb 3 (by decide)
    simp only [Mem.readSized, Mem.read32]; rw [h0, h1, h2, h3]
  | X64 =>
    have h0 := hb 0 (by decide); have h1 := hb 1 (by decide)
    have h2 := hb 2 (by decide); have h3 := hb 3 (by decide)
    have h4 := hb 4 (by decide); have h5 := hb 5 (by decide)
    have h6 := hb 6 (by decide); have h7 := hb 7 (by decide)
    simp only [Mem.readSized, Mem.read64]; rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem memLocalAgree_readSimdSized {rwDom roDom : BitVec 64 → Bool} {m1 m2 : Memory}
    (hm : MemLocalAgree rwDom roDom m1 m2) {sz : SimdMemSize} {ea : BitVec 64}
    (hcr : m1.canRead ea sz.bytes = true) :
    m2.canRead ea sz.bytes = true ∧ m2.readSimdSized sz ea = m1.readSimdSized sz ea := by
  obtain ⟨h2, hb⟩ := memLocalAgree_canRead hm hcr
  refine ⟨h2, ?_⟩
  cases sz with
  | B8 =>
    have h0 := hb 0 (by decide); simp only [BitVec.add_zero] at h0
    simp only [Mem.readSimdSized, h0]
  | H16 =>
    have h0 := hb 0 (by decide); have h1 := hb 1 (by decide)
    simp only [Mem.readSimdSized, Mem.read16, h0, h1]
  | S32 =>
    have h0 := hb 0 (by decide); have h1 := hb 1 (by decide)
    have h2 := hb 2 (by decide); have h3 := hb 3 (by decide)
    simp only [Mem.readSimdSized, Mem.read32, h0, h1, h2, h3]
  | D64 =>
    have h0 := hb 0 (by decide); have h1 := hb 1 (by decide)
    have h2 := hb 2 (by decide); have h3 := hb 3 (by decide)
    have h4 := hb 4 (by decide); have h5 := hb 5 (by decide)
    have h6 := hb 6 (by decide); have h7 := hb 7 (by decide)
    simp only [Mem.readSimdSized, Mem.read64, h0, h1, h2, h3, h4, h5, h6, h7]
  | Q128 =>
    have h0 := hb 0 (by decide); have h1 := hb 1 (by decide)
    have h2 := hb 2 (by decide); have h3 := hb 3 (by decide)
    have h4 := hb 4 (by decide); have h5 := hb 5 (by decide)
    have h6 := hb 6 (by decide); have h7 := hb 7 (by decide)
    have h8 := hb 8 (by decide); have h9 := hb 9 (by decide)
    have h10 := hb 10 (by decide); have h11 := hb 11 (by decide)
    have h12 := hb 12 (by decide); have h13 := hb 13 (by decide)
    have h14 := hb 14 (by decide); have h15 := hb 15 (by decide)
    simp only [Mem.readSimdSized, Mem.read128, Mem.read64]
    have e8 : ∀ k : Nat, ea + 8#64 + BitVec.ofNat 64 k = ea + BitVec.ofNat 64 (8 + k) := fun k => by bv_omega
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    rw [e8 0, e8 1, e8 2, e8 3, e8 4, e8 5, e8 6, e8 7, h8, h9, h10, h11, h12, h13, h14, h15]

private theorem memLocalAgree_canWrite {rwDom roDom : BitVec 64 → Bool} {m1 m2 : Memory}
    (hm : MemLocalAgree rwDom roDom m1 m2) {ea : BitVec 64} {n : Nat}
    (hcw : m1.canWrite ea n = true) :
    m2.canWrite ea n = true ∧
    ∀ (i : Nat), i < n → rwDom (ea + BitVec.ofNat 64 i) = true := by
  induction n generalizing ea with
  | zero => exact ⟨rfl, fun _ hi => nomatch hi⟩
  | succ k ih =>
    unfold Mem.canWrite Mem.allPerm at hcw ⊢
    simp only [Bool.and_eq_true] at hcw ⊢
    rcases hcw with ⟨hw0, hwt⟩
    have hrw0 : rwDom ea = true := by
      cases hrw : rwDom ea with
      | true => rfl
      | false =>
        cases hro : roDom ea with
        | true =>
          obtain ⟨hperm, _⟩ := hm.ro_min_perm ea hrw hro
          rcases hperm with hrx | hro'
          · rw [hrx] at hw0; cases hw0.1
          · rw [hro'] at hw0; cases hw0.1
        | false =>
          have hnone := hm.out_none ea hrw hro
          have hp : m1.perm ea = none := by unfold Mem.perm; rw [hnone]
          rw [hp] at hw0; cases hw0.1
    obtain ⟨_, _, hp2, _, _⟩ := hm.rw_agree ea hrw0
    obtain ⟨h2wt, h2rw⟩ := ih (ea := ea + 1#64) hwt
    refine ⟨⟨⟨by rw [hp2]; rfl, by rw [hp2]; rfl⟩, h2wt⟩, fun i hi => ?_⟩
    cases i with
    | zero => simpa using hrw0
    | succ j =>
      have hadd : ea + BitVec.ofNat 64 (j + 1) = (ea + 1#64) + BitVec.ofNat 64 j := by bv_omega
      rw [hadd]; exact h2rw j (by omega)

private theorem memLocalAgree_fetchMem {rwDom roDom : BitVec 64 → Bool} {m1 m2 : Memory}
    (hm : MemLocalAgree rwDom roDom m1 m2) {pc : BitVec 64} {inst : Instr}
    (hfetch : Program.pureMem.fetchMem m1 pc = some inst) :
    Program.pureMem.fetchMem m2 pc = some inst := by
  unfold CpuProgram.fetchMem at hfetch ⊢
  by_cases hpc4 : pc.toNat % 4 ≠ 0
  · simp [hpc4] at hfetch
  · simp only [hpc4, ↓reduceIte] at hfetch ⊢
    by_cases hex1 : (!m1.canExec pc 4) = true
    · simp [hex1] at hfetch
    · simp only [hex1, Bool.false_eq_true, ↓reduceIte] at hfetch
      have hce1 : m1.canExec pc 4 = true := by cases h : m1.canExec pc 4 <;> simp_all
      have hstep : ∀ a, (m1.perm a).x = true → (m2.perm a).x = true ∧ m2.read8 a = m1.read8 a := by
        intro a hx
        cases hrw : rwDom a with
        | true =>
          obtain ⟨hp1, _⟩ := hm.rw_agree a hrw
          rw [hp1] at hx; cases hx
        | false =>
          cases hro : roDom a with
          | true =>
            obtain ⟨hperm, _⟩ := hm.ro_min_perm a hrw hro
            obtain ⟨hr8, _, _, hrx_imp⟩ := hm.ro_real a hrw hro
            rcases hperm with hrx | hro'
            · exact ⟨by rw [hrx_imp hrx]; rfl, hr8⟩
            · rw [hro'] at hx; cases hx
          | false =>
            have hnone := hm.out_none a hrw hro
            have hp : m1.perm a = none := by unfold Mem.perm; rw [hnone]
            rw [hp] at hx; cases hx
      simp only [Mem.canExec, Mem.allPerm, Bool.and_eq_true] at hce1
      have hx0 : (m1.perm pc).x = true := hce1.1
      have hx1 : (m1.perm (pc + 1#64)).x = true := hce1.2.1
      have hx2 : (m1.perm (pc + 1#64 + 1#64)).x = true := hce1.2.2.1
      have hx3 : (m1.perm (pc + 1#64 + 1#64 + 1#64)).x = true := hce1.2.2.2.1
      obtain ⟨h2x0, h2r0⟩ := hstep pc hx0
      obtain ⟨h2x1, h2r1⟩ := hstep (pc + 1#64) hx1
      obtain ⟨h2x2, h2r2⟩ := hstep (pc + 1#64 + 1#64) hx2
      obtain ⟨h2x3, h2r3⟩ := hstep (pc + 1#64 + 1#64 + 1#64) hx3
      have hce2 : m2.canExec pc 4 = true := by
        simp only [Mem.canExec, Mem.allPerm, h2x0, h2x1, h2x2, h2x3, Bool.and_self]
      have hr32 : m2.read32 pc = m1.read32 pc := by
        unfold Mem.read32
        have e0 : pc + 0#64 = pc := by bv_omega
        have e2 : pc + 2#64 = pc + 1#64 + 1#64 := by bv_omega
        have e3 : pc + 3#64 = pc + 1#64 + 1#64 + 1#64 := by bv_omega
        rw [e0, e2, e3, h2r0, h2r1, h2r2, h2r3]
      simp [hce2, hr32, hfetch]

private theorem icache_eq_synced_of_rank_ge_five {st : ICacheState} (h : 5 ≤ st.rank) :
    st = .synced := by
  cases st <;> simp [ICacheState.rank] at h ⊢

private theorem memLocalAgree_fetchMem_rx {rwDom roDom : BitVec 64 → Bool} {m1 m2 : Memory}
    (hm : MemLocalAgree rwDom roDom m1 m2) {pc : BitVec 64} {inst : Instr}
    (hfetch : Program.pureMem.fetchMem m1 pc = some inst) :
    ∀ i < 4, rwDom (pc + BitVec.ofNat 64 i) = false ∧
      roDom (pc + BitVec.ofNat 64 i) = true ∧
      m1.perm (pc + BitVec.ofNat 64 i) = some Perm.rx := by
  unfold CpuProgram.fetchMem at hfetch
  by_cases hpc4 : pc.toNat % 4 ≠ 0
  · simp [hpc4] at hfetch
  · simp only [hpc4, ↓reduceIte] at hfetch
    by_cases hex1 : (!m1.canExec pc 4) = true
    · simp [hex1] at hfetch
    · have hce1 : m1.canExec pc 4 = true := by cases h : m1.canExec pc 4 <;> simp_all
      have hbyte : ∀ a, (m1.perm a).x = true → rwDom a = false ∧ roDom a = true ∧ m1.perm a = some Perm.rx := by
        intro a hx
        cases hrw : rwDom a with
        | true =>
          obtain ⟨hp1, _⟩ := hm.rw_agree a hrw
          rw [hp1] at hx; cases hx
        | false =>
          cases hro : roDom a with
          | true =>
            obtain ⟨hperm, _⟩ := hm.ro_min_perm a hrw hro
            rcases hperm with hrx | hro'
            · exact ⟨rfl, rfl, hrx⟩
            · rw [hro'] at hx; cases hx
          | false =>
            have hnone := hm.out_none a hrw hro
            have hp : m1.perm a = none := by unfold Mem.perm; rw [hnone]
            rw [hp] at hx; cases hx
      simp only [Mem.canExec, Mem.allPerm, Bool.and_eq_true] at hce1
      intro i hi
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · simpa using hbyte pc hce1.1
      · exact hbyte (pc + 1#64) hce1.2.1
      · have e2 : pc + 2#64 = pc + 1#64 + 1#64 := by bv_omega
        rw [e2]; exact hbyte _ hce1.2.2.1
      · have e3 : pc + 3#64 = pc + 1#64 + 1#64 + 1#64 := by bv_omega
        rw [e3]; exact hbyte _ hce1.2.2.2.1

private theorem memLocalAgree_write8 {rwDom roDom : BitVec 64 → Bool} {m1 m2 : Memory}
    (hm : MemLocalAgree rwDom roDom m1 m2) {ea : BitVec 64} (hrw : rwDom ea = true) (v : BitVec 8) :
    MemLocalAgree rwDom roDom (m1.write8 ea v) (m2.write8 ea v) ∧
    (∀ a, rwDom a = false → (m2.write8 ea v).cells a = m2.cells a) ∧
    (∀ a, (m2.write8 ea v).perm a = m2.perm a) := by
  have hperm_w8 : ∀ (m : Memory) a, (m.write8 ea v).perm a = m.perm a := by
    intro m a; unfold Mem.perm Mem.write8
    by_cases h : a = ea
    · subst h; simp only [↓reduceIte]
      cases m.cells a with
      | none => rfl
      | some p => rcases p with ⟨pv, _⟩; cases pv with | none => rfl | some pv' => rfl
    · simp [h]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, hperm_w8 m2⟩
  · intro a ha
    obtain ⟨hp1, hlf1, hp2, hlf2, hr8⟩ := hm.rw_agree a ha
    refine ⟨by rw [hperm_w8]; exact hp1, ?_, by rw [hperm_w8]; exact hp2, ?_, ?_⟩
    · by_cases h : a = ea
      · subst h
        unfold Mem.isLazyFree Mem.write8
        simp only [↓reduceIte]
        cases hcell : m1.cells a with
        | none => rfl
        | some p =>
          rcases p with ⟨pv, _⟩
          cases pv with
          | none => rfl
          | some pv' => rfl
      · have hc : (m1.write8 ea v).cells a = m1.cells a := by simp [Mem.write8, h]
        unfold Mem.isLazyFree; rw [hc]; exact hlf1
    · by_cases h : a = ea
      · subst h
        unfold Mem.isLazyFree Mem.write8
        simp only [↓reduceIte]
        cases hcell : m2.cells a with
        | none => rfl
        | some p =>
          rcases p with ⟨pv, _⟩
          cases pv with
          | none => rfl
          | some pv' => rfl
      · have hc : (m2.write8 ea v).cells a = m2.cells a := by simp [Mem.write8, h]
        unfold Mem.isLazyFree; rw [hc]; exact hlf2
    · by_cases h : a = ea
      · subst h; simp [Mem.read8, Mem.write8]
      · have hc1 : (m1.write8 ea v).cells a = m1.cells a := by simp [Mem.write8, h]
        have hc2 : (m2.write8 ea v).cells a = m2.cells a := by simp [Mem.write8, h]
        unfold Mem.read8; rw [hc1, hc2]; exact hr8
  · intro a hnrw hro
    have hne : a ≠ ea := fun heq => by subst heq; rw [hrw] at hnrw; cases hnrw
    have hc : (m1.write8 ea v).cells a = m1.cells a := by simp [Mem.write8, hne]
    obtain ⟨hp, hlf⟩ := hm.ro_min_perm a hnrw hro
    exact ⟨by unfold Mem.perm; rw [hc]; exact hp, by unfold Mem.isLazyFree; rw [hc]; exact hlf⟩
  · intro a hnrw hro
    have hne : a ≠ ea := fun heq => by subst heq; rw [hrw] at hnrw; cases hnrw
    have hc1 : (m1.write8 ea v).cells a = m1.cells a := by simp [Mem.write8, hne]
    have hc2 : (m2.write8 ea v).cells a = m2.cells a := by simp [Mem.write8, hne]
    obtain ⟨hr8, hnlf, hpr, hrx⟩ := hm.ro_real a hnrw hro
    exact ⟨by unfold Mem.read8; rw [hc1, hc2]; exact hr8,
           by unfold Mem.isLazyFree; rw [hc2]; exact hnlf,
           by unfold Mem.perm; rw [hc2]; exact hpr,
           fun h => by unfold Mem.perm at h ⊢; rw [hc1] at h; rw [hc2]; exact hrx h⟩
  · intro a hnrw hnro
    have hne : a ≠ ea := fun heq => by subst heq; rw [hrw] at hnrw; cases hnrw
    simp [Mem.write8, hne, hm.out_none a hnrw hnro]
  · intro a hnrw
    have hne : a ≠ ea := fun heq => by subst heq; rw [hrw] at hnrw; cases hnrw
    simp [Mem.write8, hne]

private theorem memWriteChain {rwDom roDom : BitVec 64 → Bool} {m2 m1' m2' m1'' m2'' : Memory}
    (h1 : MemLocalAgree rwDom roDom m1' m2' ∧ (∀ a, rwDom a = false → m2'.cells a = m2.cells a) ∧
          (∀ a, m2'.perm a = m2.perm a))
    (h2 : MemLocalAgree rwDom roDom m1' m2' →
          MemLocalAgree rwDom roDom m1'' m2'' ∧ (∀ a, rwDom a = false → m2''.cells a = m2'.cells a) ∧
          (∀ a, m2''.perm a = m2'.perm a)) :
    MemLocalAgree rwDom roDom m1'' m2'' ∧ (∀ a, rwDom a = false → m2''.cells a = m2.cells a) ∧
    (∀ a, m2''.perm a = m2.perm a) := by
  obtain ⟨hm', hf', hp'⟩ := h1
  obtain ⟨hm'', hf'', hp''⟩ := h2 hm'
  exact ⟨hm'', fun a ha => (hf'' a ha).trans (hf' a ha), fun a => (hp'' a).trans (hp' a)⟩

private theorem memLocalAgree_write64 {rwDom roDom : BitVec 64 → Bool} {m1 m2 : Memory}
    (hm : MemLocalAgree rwDom roDom m1 m2) {ea : BitVec 64}
    (hrw : ∀ i, i < 8 → rwDom (ea + BitVec.ofNat 64 i) = true) (v : BitVec 64) :
    MemLocalAgree rwDom roDom (m1.write64 ea v) (m2.write64 ea v) ∧
    (∀ a, rwDom a = false → (m2.write64 ea v).cells a = m2.cells a) ∧
    (∀ a, (m2.write64 ea v).perm a = m2.perm a) := by
  dsimp only [Mem.write64]
  refine memWriteChain (memLocalAgree_write8 hm (hrw 0 (by omega)) (v.extractLsb' 0 8)) fun hm1 => ?_
  refine memWriteChain (memLocalAgree_write8 hm1 (hrw 1 (by omega)) (v.extractLsb' 8 8)) fun hm2 => ?_
  refine memWriteChain (memLocalAgree_write8 hm2 (hrw 2 (by omega)) (v.extractLsb' 16 8)) fun hm3 => ?_
  refine memWriteChain (memLocalAgree_write8 hm3 (hrw 3 (by omega)) (v.extractLsb' 24 8)) fun hm4 => ?_
  refine memWriteChain (memLocalAgree_write8 hm4 (hrw 4 (by omega)) (v.extractLsb' 32 8)) fun hm5 => ?_
  refine memWriteChain (memLocalAgree_write8 hm5 (hrw 5 (by omega)) (v.extractLsb' 40 8)) fun hm6 => ?_
  refine memWriteChain (memLocalAgree_write8 hm6 (hrw 6 (by omega)) (v.extractLsb' 48 8)) fun hm7 => ?_
  exact memLocalAgree_write8 hm7 (hrw 7 (by omega)) (v.extractLsb' 56 8)

private theorem memLocalAgree_writeSized {rwDom roDom : BitVec 64 → Bool} {m1 m2 : Memory}
    (hm : MemLocalAgree rwDom roDom m1 m2) {sz : MemWidth} {ea : BitVec 64}
    (hrw : ∀ i, i < sz.bytes → rwDom (ea + BitVec.ofNat 64 i) = true) (v : BitVec 64) :
    MemLocalAgree rwDom roDom (m1.writeSized sz ea v) (m2.writeSized sz ea v) ∧
    (∀ a, rwDom a = false → (m2.writeSized sz ea v).cells a = m2.cells a) ∧
    (∀ a, (m2.writeSized sz ea v).perm a = m2.perm a) := by
  cases sz with
  | B8 =>
    have h0 := hrw 0 (by decide); simp only [BitVec.add_zero] at h0
    exact memLocalAgree_write8 hm h0 _
  | H16 =>
    dsimp only [Mem.writeSized, Mem.write16]
    exact memWriteChain (memLocalAgree_write8 hm (hrw 0 (by decide)) _) fun hm1 =>
      memLocalAgree_write8 hm1 (hrw 1 (by decide)) _
  | W32 =>
    dsimp only [Mem.writeSized, Mem.write32]
    refine memWriteChain (memLocalAgree_write8 hm (hrw 0 (by decide)) (BitVec.extractLsb' 0 8 (v.truncate 32))) fun hm1 => ?_
    refine memWriteChain (memLocalAgree_write8 hm1 (hrw 1 (by decide)) (BitVec.extractLsb' 8 8 (v.truncate 32))) fun hm2 => ?_
    refine memWriteChain (memLocalAgree_write8 hm2 (hrw 2 (by decide)) (BitVec.extractLsb' 16 8 (v.truncate 32))) fun hm3 => ?_
    exact memLocalAgree_write8 hm3 (hrw 3 (by decide)) (BitVec.extractLsb' 24 8 (v.truncate 32))
  | X64 => exact memLocalAgree_write64 hm hrw v

private theorem memLocalAgree_writeSimdSized {rwDom roDom : BitVec 64 → Bool} {m1 m2 : Memory}
    (hm : MemLocalAgree rwDom roDom m1 m2) {sz : SimdMemSize} {ea : BitVec 64}
    (hrw : ∀ i, i < sz.bytes → rwDom (ea + BitVec.ofNat 64 i) = true) (v : BitVec 128) :
    MemLocalAgree rwDom roDom (m1.writeSimdSized sz ea v) (m2.writeSimdSized sz ea v) ∧
    (∀ a, rwDom a = false → (m2.writeSimdSized sz ea v).cells a = m2.cells a) ∧
    (∀ a, (m2.writeSimdSized sz ea v).perm a = m2.perm a) := by
  cases sz with
  | B8 =>
    have h0 := hrw 0 (by decide); simp only [BitVec.add_zero] at h0
    exact memLocalAgree_write8 hm h0 _
  | H16 =>
    dsimp only [Mem.writeSimdSized, Mem.write16]
    exact memWriteChain (memLocalAgree_write8 hm (hrw 0 (by decide)) _) fun hm1 =>
      memLocalAgree_write8 hm1 (hrw 1 (by decide)) _
  | S32 =>
    dsimp only [Mem.writeSimdSized, Mem.write32]
    refine memWriteChain (memLocalAgree_write8 hm (hrw 0 (by decide)) (BitVec.extractLsb' 0 8 (v.truncate 32))) fun hm1 => ?_
    refine memWriteChain (memLocalAgree_write8 hm1 (hrw 1 (by decide)) (BitVec.extractLsb' 8 8 (v.truncate 32))) fun hm2 => ?_
    refine memWriteChain (memLocalAgree_write8 hm2 (hrw 2 (by decide)) (BitVec.extractLsb' 16 8 (v.truncate 32))) fun hm3 => ?_
    exact memLocalAgree_write8 hm3 (hrw 3 (by decide)) (BitVec.extractLsb' 24 8 (v.truncate 32))
  | D64 => exact memLocalAgree_write64 hm hrw _
  | Q128 =>
    dsimp only [Mem.writeSimdSized, Mem.write128]
    refine memWriteChain (memLocalAgree_write64 hm (fun i hi => hrw i (by simp [SimdMemSize.bytes]; omega)) (v.extractLsb' 0 64)) fun hm1 => ?_
    exact memLocalAgree_write64 hm1 (fun i hi => by
      have : ea + 8#64 + BitVec.ofNat 64 i = ea + BitVec.ofNat 64 (8 + i) := by bv_omega
      rw [this]; exact hrw (8 + i) (by simp [SimdMemSize.bytes]; omega)) (v.extractLsb' 64 64)

private structure SameCpu (s1 s2 : Arm64.State) : Prop where
  regs : s1.regs = s2.regs
  vregs : s1.vregs = s2.vregs
  sp : s1.sp = s2.sp
  pc : s1.pc = s2.pc
  pstate : s1.pstate = s2.pstate
  tpidr : s1.tpidrEl0 = s2.tpidrEl0
  fpsr : s1.fpsr = s2.fpsr
  fpcr : s1.fpcr = s2.fpcr
  cpu : s1.cpu = s2.cpu
  status : s1.status = s2.status

private theorem SameCpu.machineRegs {s1 s2 : Arm64.State} (h : SameCpu s1 s2) :
    MachineRegs.ofState s1 = MachineRegs.ofState s2 := by
  unfold MachineRegs.ofState
  rw [h.regs, h.vregs, h.sp, h.pstate, h.fpsr]

private structure SimStep (rwDom roDom : BitVec 64 → Bool) (s1 s2 s1' s2' : Arm64.State) : Prop where
  cpu : SameCpu s1' s2'
  mem : MemLocalAgree rwDom roDom s1'.mem s2'.mem
  frame : ∀ a, rwDom a = false → s2'.mem.cells a = s2.mem.cells a
  perm : ∀ a, s2'.mem.perm a = s2.mem.perm a
  tpidr : s2'.tpidrEl0 = s2.tpidrEl0
  dit : s2'.dit = s2.dit
  os : s2'.os = s2.os
  exclFails : s2'.exclFails = s2.exclFails
  tbi0_1 : s1'.tbi0 = s1.tbi0

private theorem simStep_pure_noMem {rwDom roDom : BitVec 64 → Bool} {s1 s2 s1' s2' : Arm64.State}
    (hmem : MemLocalAgree rwDom roDom s1.mem s2.mem)
    (hcpu' : SameCpu s1' s2')
    (hm1 : s1'.mem = s1.mem) (hm2 : s2'.mem = s2.mem)
    (htp : s2'.tpidrEl0 = s2.tpidrEl0) (hdit : s2'.dit = s2.dit)
    (hos : s2'.os = s2.os) (hef : s2'.exclFails = s2.exclFails)
    (htbi1 : s1'.tbi0 = s1.tbi0) :
    SimStep rwDom roDom s1 s2 s1' s2' :=
  ⟨hcpu', hm1 ▸ hm2 ▸ hmem, fun _ _ => by rw [hm2], fun _ => by rw [hm2], htp, hdit, hos, hef, htbi1⟩

private def PureNoMemRes (m1 m2 : Memory) (tp1 : BitVec 64) (tbi1 : Bool) (s1' s2' : Arm64.State) : Prop :=
  SameCpu s1' s2' ∧ s1'.mem = m1 ∧ s2'.mem = m2 ∧ s2'.tpidrEl0 = tp1 ∧ s1'.tbi0 = tbi1

private theorem pureNoMemRes_ite {c : Prop} {d : Decidable c} {m1 m2 : Memory} {tp1 : BitVec 64} {tbi1 : Bool}
    {a1 b1 a2 b2 : Arm64.State}
    (ht : PureNoMemRes m1 m2 tp1 tbi1 a1 a2) (hf : PureNoMemRes m1 m2 tp1 tbi1 b1 b2) :
    PureNoMemRes m1 m2 tp1 tbi1 (@ite _ c d a1 b1) (@ite _ c d a2 b2) := by
  by_cases h : c <;> simp [h, ht, hf]

private def isPureNoMemInstr : Instr → Bool
  | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield .. | .extr ..
  | .logicalShift .. | .addSubShift .. | .addSubExt .. | .addSubCarry ..
  | .condCompareReg .. | .condCompareImm .. | .condSelect ..
  | .dataProc1 .. | .dataProc2 .. | .dataProc3 .. | .crc32 ..
  | .b .. | .bl .. | .bCond .. | .br .. | .blr .. | .ret .. | .cbz .. | .tbz ..
  | .nop | .hint .. | .barrier .. | .prfm .. | .prfmLit ..
  | .aes .. | .fmovGprVec .. | .simdImmShift .. | .simdInsDup ..
  | .simdThreeSame .. | .simdTwoRegMisc .. | .simdAcrossLanes .. | .simdPermute ..
  | .simdExt .. | .fpDataProc1 .. | .fpDataProc2 .. | .fpCompare .. | .fpImm ..
  | .fpCondCompare .. | .fpCondSelect .. | .fpDataProc3 .. | .fpFixedConv ..
  | .simdTbl .. | .simdAddpScalar .. | .simdDupScalar .. | .simdShlScalar ..
  | .simdPmull .. | .simdThreeDiff ..
  | .cryptoSha2Reg .. | .cryptoSha3Reg .. | .cryptoSha512Reg2 .. | .cryptoSha512Reg3 ..
  | .cryptoSha3FourReg .. | .cryptoXar ..
  | .simdFabdScalar .. | .simdIntToFpScalar .. | .simdFpToIntScalar ..
  | .simdFmulElem2s .. | .simdFaddpScalar .. | .simdElem .. | .simdScalar .. => true
  | _ => false

private theorem pureNoMemRes_advancePC {m1 m2 : Memory} {tp1 : BitVec 64} {tbi1 : Bool} {s1 s2 : Arm64.State}
    (h : PureNoMemRes m1 m2 tp1 tbi1 s1 s2) :
    PureNoMemRes m1 m2 tp1 tbi1 s1.advancePC s2.advancePC :=
  ⟨⟨h.1.regs, h.1.vregs, h.1.sp, by simp [CpuState.advancePC, h.1.pc],
    h.1.pstate, h.1.tpidr, h.1.fpsr, h.1.fpcr, h.1.cpu, h.1.status⟩,
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private theorem pureNoMemRes_setPC {m1 m2 : Memory} {tp1 : BitVec 64} {tbi1 : Bool} {s1 s2 : Arm64.State}
    {pc : BitVec 64} (h : PureNoMemRes m1 m2 tp1 tbi1 s1 s2) :
    PureNoMemRes m1 m2 tp1 tbi1 (s1.setPC pc) (s2.setPC pc) :=
  ⟨⟨h.1.regs, h.1.vregs, h.1.sp, rfl, h.1.pstate, h.1.tpidr, h.1.fpsr, h.1.fpcr,
    h.1.cpu, h.1.status⟩,
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private theorem pureNoMemRes_setPState {m1 m2 : Memory} {tp1 : BitVec 64} {tbi1 : Bool} {s1 s2 : Arm64.State}
    {ps : PState} (h : PureNoMemRes m1 m2 tp1 tbi1 s1 s2) :
    PureNoMemRes m1 m2 tp1 tbi1 (s1.setPState ps) (s2.setPState ps) :=
  ⟨⟨h.1.regs, h.1.vregs, h.1.sp, h.1.pc, rfl, h.1.tpidr, h.1.fpsr, h.1.fpcr,
    h.1.cpu, h.1.status⟩,
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private theorem pureNoMemRes_setStatus {m1 m2 : Memory} {tp1 : BitVec 64} {tbi1 : Bool} {s1 s2 : Arm64.State}
    {st : ExecStatus} (h : PureNoMemRes m1 m2 tp1 tbi1 s1 s2) :
    PureNoMemRes m1 m2 tp1 tbi1 (s1.setStatus st) (s2.setStatus st) :=
  ⟨⟨h.1.regs, h.1.vregs, h.1.sp, h.1.pc, h.1.pstate, h.1.tpidr, h.1.fpsr, h.1.fpcr,
    h.1.cpu, rfl⟩,
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private theorem pureNoMemRes_orFpsr {m1 m2 : Memory} {tp1 : BitVec 64} {tbi1 : Bool} {s1 s2 : Arm64.State}
    {fl : BitVec 32} (h : PureNoMemRes m1 m2 tp1 tbi1 s1 s2) :
    PureNoMemRes m1 m2 tp1 tbi1 (s1.orFpsr fl) (s2.orFpsr fl) :=
  ⟨⟨h.1.regs, h.1.vregs, h.1.sp, h.1.pc, h.1.pstate, h.1.tpidr,
    by simp [CpuState.orFpsr, h.1.fpsr], h.1.fpcr, h.1.cpu, h.1.status⟩,
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private theorem pureNoMemRes_clearExclMon {m1 m2 : Memory} {tp1 : BitVec 64} {tbi1 : Bool} {s1 s2 : Arm64.State}
    (h : PureNoMemRes m1 m2 tp1 tbi1 s1 s2) :
    PureNoMemRes m1 m2 tp1 tbi1 s1.clearExclMon s2.clearExclMon :=
  ⟨⟨h.1.regs, h.1.vregs, h.1.sp, h.1.pc, h.1.pstate, h.1.tpidr, h.1.fpsr, h.1.fpcr,
    h.1.cpu, h.1.status⟩,
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private theorem pureNoMemRes_dsbIcache {m1 m2 : Memory} {tp1 : BitVec 64} {tbi1 : Bool} {s1 s2 : Arm64.State}
    (h : PureNoMemRes m1 m2 tp1 tbi1 s1 s2) :
    PureNoMemRes m1 m2 tp1 tbi1 s1.dsbIcache s2.dsbIcache :=
  ⟨⟨h.1.regs, h.1.vregs, h.1.sp, h.1.pc, h.1.pstate, h.1.tpidr, h.1.fpsr, h.1.fpcr,
    h.1.cpu, h.1.status⟩,
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private theorem pureNoMemRes_isbIcache {m1 m2 : Memory} {tp1 : BitVec 64} {tbi1 : Bool} {s1 s2 : Arm64.State}
    (h : PureNoMemRes m1 m2 tp1 tbi1 s1 s2) :
    PureNoMemRes m1 m2 tp1 tbi1 s1.isbIcache s2.isbIcache :=
  ⟨⟨h.1.regs, h.1.vregs, h.1.sp, h.1.pc, h.1.pstate, h.1.tpidr, h.1.fpsr, h.1.fpcr,
    h.1.cpu, h.1.status⟩,
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private theorem pureNoMemRes_writeReg64 {m1 m2 : Memory} {tp1 : BitVec 64} {tbi1 : Bool} {s1 s2 : Arm64.State}
    {r : Reg} {v : BitVec 64} (h : PureNoMemRes m1 m2 tp1 tbi1 s1 s2) :
    PureNoMemRes m1 m2 tp1 tbi1 (s1.writeReg64 r v) (s2.writeReg64 r v) := by
  cases r with
  | gpr idx =>
    dsimp only [CpuState.writeReg64]
    split
    · exact h
    · exact ⟨⟨by simp [h.1.regs], h.1.vregs, h.1.sp, h.1.pc, h.1.pstate, h.1.tpidr, h.1.fpsr, h.1.fpcr,
        h.1.cpu, h.1.status⟩,
        h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  | sp => exact ⟨⟨h.1.regs, h.1.vregs, rfl, h.1.pc, h.1.pstate, h.1.tpidr, h.1.fpsr, h.1.fpcr,
      h.1.cpu, h.1.status⟩,
      h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  | xzr => exact h

private theorem pureNoMemRes_writeReg32 {m1 m2 : Memory} {tp1 : BitVec 64} {tbi1 : Bool} {s1 s2 : Arm64.State}
    {r : Reg} {v : BitVec 32} (h : PureNoMemRes m1 m2 tp1 tbi1 s1 s2) :
    PureNoMemRes m1 m2 tp1 tbi1 (s1.writeReg32 r v) (s2.writeReg32 r v) :=
  pureNoMemRes_writeReg64 h

private theorem pureNoMemRes_writeReg {m1 m2 : Memory} {tp1 : BitVec 64} {tbi1 : Bool} {s1 s2 : Arm64.State}
    {w : Width} {r : Reg} {v : BitVec 64} (h : PureNoMemRes m1 m2 tp1 tbi1 s1 s2) :
    PureNoMemRes m1 m2 tp1 tbi1 (s1.writeReg w r v) (s2.writeReg w r v) := by
  cases w with
  | W32 => exact pureNoMemRes_writeReg32 h
  | W64 => exact pureNoMemRes_writeReg64 h

private theorem pureNoMemRes_writeVReg128 {m1 m2 : Memory} {tp1 : BitVec 64} {tbi1 : Bool} {s1 s2 : Arm64.State}
    {r : VReg} {v : BitVec 128} (h : PureNoMemRes m1 m2 tp1 tbi1 s1 s2) :
    PureNoMemRes m1 m2 tp1 tbi1 (s1.writeVReg128 r v) (s2.writeVReg128 r v) :=
  ⟨⟨h.1.regs, by simp [CpuState.writeVReg128, h.1.vregs], h.1.sp, h.1.pc, h.1.pstate,
    h.1.tpidr, h.1.fpsr, h.1.fpcr, h.1.cpu, h.1.status⟩,
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private theorem pureNoMemRes_writeVReg64 {m1 m2 : Memory} {tp1 : BitVec 64} {tbi1 : Bool} {s1 s2 : Arm64.State}
    {r : VReg} {v : BitVec 64} (h : PureNoMemRes m1 m2 tp1 tbi1 s1 s2) :
    PureNoMemRes m1 m2 tp1 tbi1 (s1.writeVReg64 r v) (s2.writeVReg64 r v) :=
  pureNoMemRes_writeVReg128 h

private theorem pureNoMemRes_writeVReg32 {m1 m2 : Memory} {tp1 : BitVec 64} {tbi1 : Bool} {s1 s2 : Arm64.State}
    {r : VReg} {v : BitVec 32} (h : PureNoMemRes m1 m2 tp1 tbi1 s1 s2) :
    PureNoMemRes m1 m2 tp1 tbi1 (s1.writeVReg32 r v) (s2.writeVReg32 r v) :=
  pureNoMemRes_writeVReg128 h

private theorem pureNoMemRes_writeVReg16 {m1 m2 : Memory} {tp1 : BitVec 64} {tbi1 : Bool} {s1 s2 : Arm64.State}
    {r : VReg} {v : BitVec 16} (h : PureNoMemRes m1 m2 tp1 tbi1 s1 s2) :
    PureNoMemRes m1 m2 tp1 tbi1 (s1.writeVReg16 r v) (s2.writeVReg16 r v) :=
  pureNoMemRes_writeVReg128 h

private theorem pureNoMemRes_applySimdResult {m1 m2 : Memory} {tp1 : BitVec 64} {tbi1 : Bool}
    {s1 s2 : Arm64.State} {rd : VReg} {res : Except String (BitVec 128)}
    (h : PureNoMemRes m1 m2 tp1 tbi1 s1 s2) :
    PureNoMemRes m1 m2 tp1 tbi1 (applySimdResult s1 rd res) (applySimdResult s2 rd res) := by
  unfold applySimdResult
  cases res with
  | error e => exact pureNoMemRes_setStatus h
  | ok v => exact pureNoMemRes_advancePC (pureNoMemRes_writeVReg128 h)

private theorem pureNoMemRes_applySimdSatResult {m1 m2 : Memory} {tp1 : BitVec 64} {tbi1 : Bool}
    {s1 s2 : Arm64.State} {rd : VReg} {res : Except String (BitVec 128)} {fl : Option (BitVec 32)}
    (h : PureNoMemRes m1 m2 tp1 tbi1 s1 s2) :
    PureNoMemRes m1 m2 tp1 tbi1 (applySimdSatResult s1 rd res fl) (applySimdSatResult s2 rd res fl) := by
  unfold applySimdSatResult
  cases res with
  | error e => exact pureNoMemRes_setStatus h
  | ok v =>
    cases fl with
    | none => exact pureNoMemRes_advancePC (pureNoMemRes_writeVReg128 h)
    | some f => exact pureNoMemRes_advancePC (pureNoMemRes_orFpsr (pureNoMemRes_writeVReg128 h))

private theorem pureNoMemRes_option {α : Type} {x : Option α} {m1 m2 : Memory} {tp1 : BitVec 64} {tbi1 : Bool}
    {f1 f2 : α → Arm64.State} {d1 d2 : Arm64.State}
    (hs : ∀ a, PureNoMemRes m1 m2 tp1 tbi1 (f1 a) (f2 a))
    (hn : PureNoMemRes m1 m2 tp1 tbi1 d1 d2) :
    PureNoMemRes m1 m2 tp1 tbi1 (match x with | some a => f1 a | none => d1)
      (match x with | some a => f2 a | none => d2) := by
  cases x with | some a => exact hs a | none => exact hn

private theorem pureNoMemRes_except {ε α : Type} {x : Except ε α} {m1 m2 : Memory} {tp1 : BitVec 64} {tbi1 : Bool}
    {f1 f2 : α → Arm64.State} {e1 e2 : ε → Arm64.State}
    (hok : ∀ a, PureNoMemRes m1 m2 tp1 tbi1 (f1 a) (f2 a))
    (herr : ∀ e, PureNoMemRes m1 m2 tp1 tbi1 (e1 e) (e2 e)) :
    PureNoMemRes m1 m2 tp1 tbi1 (match x with | .ok a => f1 a | .error e => e1 e)
      (match x with | .ok a => f2 a | .error e => e2 e) := by
  cases x with | ok a => exact hok a | error e => exact herr e

private theorem execInstPure_pureNoMem_agree
    {inst : Instr} {regs1 : RegFile} {vregs1 : VRegFile} {sp1 pc1 : BitVec 64} {ps1 : PState}
    {m1 m2 : Memory} {tp1 : BitVec 64} {fpsr1 fpcr1 : BitVec 32} {tbi1 tbi2 dit1 dit2 : Bool}
    {ef1 ef2 : List Bool} {em1 em2 : Option ExclMonitor} {cpu1 : CpuProfile}
    {sve1 sve2 : SveState} {ic1 ic2 : BitVec 64 → ICacheState} {st1 : ExecStatus} {os1 os2 : LinuxOsState}
    (hnm : isPureNoMemInstr inst = true) :
    PureNoMemRes m1 m2 tp1 tbi1
      (execInstPure inst ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, tbi1, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩)
      (execInstPure inst ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩) := by
  cases inst
  case simdElem op =>
    cases op with
    | int _ _ opi _ _ _ _ _ =>
      cases opi <;> dsimp only [execInstPure, CpuState.readVReg128] <;>
        (try cases cpu1.rdm) <;> (try simp only [Bool.false_eq_true, ↓reduceIte]) <;>
        repeat' first
          | apply pureNoMemRes_ite
          | apply pureNoMemRes_setStatus
          | apply pureNoMemRes_applySimdSatResult
          | exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    | dot _ _ _ _ _ _ =>
      dsimp only [execInstPure, CpuState.readVReg128]
      cases cpu1.dotprod <;> (try simp only [Bool.false_eq_true, ↓reduceIte]) <;>
        repeat' first
          | apply pureNoMemRes_ite
          | apply pureNoMemRes_setStatus
          | apply pureNoMemRes_applySimdSatResult
          | exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    | fp _ _ _ prec _ _ _ _ =>
      cases prec <;> dsimp only [execInstPure, CpuState.readVReg128] <;>
        (try cases cpu1.fp16) <;> (try simp only [Bool.false_eq_true, ↓reduceIte]) <;>
        repeat' first
          | apply pureNoMemRes_ite
          | apply pureNoMemRes_setStatus
          | apply pureNoMemRes_applySimdSatResult
          | exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  all_goals first
    | (simp [isPureNoMemInstr] at hnm; done)
    | (dsimp only [execInstPure, execAddSubImm, execLogicalImm, execMoveWide, execBitfield,
        execLogicalShift, execAddSubShift, execAddSubExt, execAddSubCarry,
        execCondCompare, execCondSelect, execDataProc1, execDataProc2, execDataProc3,
        CpuState.readReg64, CpuState.readReg32, CpuState.readReg,
        CpuState.readVReg128, CpuState.readVReg64, CpuState.readVReg32, CpuState.readVReg16]
       repeat' first
         | intro _
         | apply pureNoMemRes_ite
         | apply pureNoMemRes_advancePC
         | apply pureNoMemRes_setPC
         | apply pureNoMemRes_setPState
         | apply pureNoMemRes_setStatus
         | apply pureNoMemRes_orFpsr
         | apply pureNoMemRes_clearExclMon
         | apply pureNoMemRes_dsbIcache
         | apply pureNoMemRes_isbIcache
         | apply pureNoMemRes_writeReg
         | apply pureNoMemRes_writeReg64
         | apply pureNoMemRes_writeReg32
         | apply pureNoMemRes_writeVReg128
         | apply pureNoMemRes_writeVReg64
         | apply pureNoMemRes_writeVReg32
         | apply pureNoMemRes_writeVReg16
         | apply pureNoMemRes_applySimdResult
         | apply pureNoMemRes_applySimdSatResult
         | apply pureNoMemRes_option
         | apply pureNoMemRes_except
         | exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
         | split)

private theorem memLocalAgree_simdStoreRegs_zero {rwDom roDom : BitVec 64 → Bool} :
    ∀ (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (m1 m2 : Memory),
      MemLocalAgree rwDom roDom m1 m2 →
      (∀ i < 16 * n, rwDom (ea + BitVec.ofNat 64 i) = true) →
      MemLocalAgree rwDom roDom
        (simdStoreRegs .Q128 (fun _ => 0#128) n vt ea m1)
        (simdStoreRegs .Q128 (fun _ => 0#128) n vt ea m2) ∧
      (∀ a, rwDom a = false →
        (simdStoreRegs .Q128 (fun _ => 0#128) n vt ea m2).cells a = m2.cells a) ∧
      (∀ a, (simdStoreRegs .Q128 (fun _ => 0#128) n vt ea m2).perm a = m2.perm a)
  | 0, _, _, _, _, hm, _ => ⟨hm, fun _ _ => rfl, fun _ => rfl⟩
  | n + 1, vt, ea, m1, m2, hm, hrw => by
    simp only [simdStoreRegs]
    have h1 : ∀ i < SimdMemSize.Q128.bytes, rwDom (ea + BitVec.ofNat 64 i) = true :=
      fun i hi => hrw i (by change i < 16 at hi; omega)
    have hrest : ∀ i < 16 * n,
        rwDom (ea + BitVec.ofNat 64 SimdMemSize.Q128.bytes + BitVec.ofNat 64 i) = true := by
      intro i hi
      have e : ea + BitVec.ofNat 64 SimdMemSize.Q128.bytes + BitVec.ofNat 64 i =
          ea + BitVec.ofNat 64 (16 + i) := by
        change ea + 16#64 + BitVec.ofNat 64 i = _; bv_omega
      rw [e]; exact hrw (16 + i) (by omega)
    exact memWriteChain (memLocalAgree_writeSimdSized hm h1 0#128) fun hm1 =>
      memLocalAgree_simdStoreRegs_zero n (vt + 1#5) _ _ _ hm1 hrest

private theorem memLocalAgree_dcZva {rwDom roDom : BitVec 64 → Bool} {m1 m2 : Memory}
    {g : CacheLineSize} {ea : BitVec 64} (hmem : MemLocalAgree rwDom roDom m1 m2)
    (hrw : ∀ i < g.bytes, rwDom (ea + BitVec.ofNat 64 i) = true) :
    MemLocalAgree rwDom roDom
      (simdStoreRegs .Q128 (fun _ => 0#128) g.quads 0#5 ea m1)
      (simdStoreRegs .Q128 (fun _ => 0#128) g.quads 0#5 ea m2) ∧
    (∀ a, rwDom a = false →
      (simdStoreRegs .Q128 (fun _ => 0#128) g.quads 0#5 ea m2).cells a = m2.cells a) ∧
    (∀ a, (simdStoreRegs .Q128 (fun _ => 0#128) g.quads 0#5 ea m2).perm a = m2.perm a) :=
  memLocalAgree_simdStoreRegs_zero g.quads 0#5 ea m1 m2 hmem fun i hi =>
    hrw i (by cases g <;> simp_all [CacheLineSize.bytes, CacheLineSize.quads])

private theorem untagDataAddr_false {regs : RegFile} {vregs : VRegFile} {sp pc : BitVec 64}
    {ps : PState} {m : Memory} {tp : BitVec 64} {fpsr fpcr : BitVec 32} {dit : Bool}
    {ef : List Bool} {em : Option ExclMonitor} {cpu : CpuProfile}
    {sve : SveState} {ic : BitVec 64 → ICacheState} {st : ExecStatus}
    {os : LinuxOsState} (ea : BitVec 64) :
    (⟨regs, vregs, sp, pc, ps, m, tp, fpsr, fpcr, false, dit, ef, em, cpu, sve, ic, st, os⟩ : Arm64.State).untagDataAddr ea = ea :=
  rfl

private theorem untagDataAddr_eq_of_canRead_other {m1 : Memory} (s2 : Arm64.State)
    (hva1 : UserVaMapped m1) {ea : BitVec 64} {n : Nat}
    (hpos : 0 < n) (hn : n ≤ 2 ^ 64) (hcr : m1.canRead ea n = true) :
    s2.untagDataAddr ea = ea := by
  have hb := AtomSep.va_bound_of_canRead hva1 hpos hn hcr
  exact AtomSep.untagDataAddr_eq_of_lt_2_48 s2 (by unfold Arm64.USER_VA_LIMIT at hb; omega)

private theorem untagDataAddr_eq_of_canWrite_other {m1 : Memory} (s2 : Arm64.State)
    (hva1 : UserVaMapped m1) {ea : BitVec 64} {n : Nat}
    (hpos : 0 < n) (hn : n ≤ 2 ^ 64) (hcw : m1.canWrite ea n = true) :
    s2.untagDataAddr ea = ea := by
  have hb := AtomSep.va_bound_of_canWrite hva1 hpos hn hcw
  exact AtomSep.untagDataAddr_eq_of_lt_2_48 s2 (by unfold Arm64.USER_VA_LIMIT at hb; omega)

private theorem toNat_lt_2_48_of_aligned64 {rawEa : BitVec 64}
    (hb : (rawEa &&& ~~~63#64).toNat + 64 ≤ 2 ^ 48) :
    rawEa.toNat < 2 ^ 48 := by
  have h1 : rawEa &&& ~~~63#64 = (rawEa >>> 6) <<< 6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    by_cases h6 : i < 6
    · have hlt : (63#64).getLsbD i = true := by
        match i, h6 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => decide
      simp [h6, hlt]
    · have hge : 6 ≤ i := Nat.le_of_not_lt h6
      have hfl : (63#64).getLsbD i = false := by
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
        rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 63 % 2 ^ 64 < 2 ^ 6)
          (Nat.pow_le_pow_right (by decide) hge))]
        rfl
      simp [h6, hge, hfl]
  rw [h1, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight] at hb
  have hbound : rawEa.toNat < 2 ^ 64 := rawEa.isLt
  have hmul : (rawEa.toNat >>> 6) <<< 6 = (rawEa.toNat / 64) * 64 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [hmul, Nat.mod_eq_of_lt (by omega)] at hb
  omega

private theorem toNat_lt_2_48_of_aligned {g : CacheLineSize} {rawEa : BitVec 64}
    (hb : (rawEa &&& g.alignMask).toNat + g.bytes ≤ 2 ^ 48) :
    rawEa.toNat < 2 ^ 48 := by
  cases g with
  | b64 => exact toNat_lt_2_48_of_aligned64 hb
  | b128 =>
    have h1 : rawEa &&& ~~~127#64 = (rawEa >>> 7) <<< 7 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
      by_cases h7 : i < 7
      · have hlt : (127#64).getLsbD i = true := by
          match i, h7 with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => decide
        simp [h7, hlt]
      · have hge : 7 ≤ i := Nat.le_of_not_lt h7
        have hfl : (127#64).getLsbD i = false := by
          simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
          rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 127 % 2 ^ 64 < 2 ^ 7)
            (Nat.pow_le_pow_right (by decide) hge))]
          rfl
        simp [h7, hge, hfl]
    change (rawEa &&& ~~~127#64).toNat + 128 ≤ 2 ^ 48 at hb
    rw [h1, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight] at hb
    have hbound : rawEa.toNat < 2 ^ 64 := rawEa.isLt
    have hmul : (rawEa.toNat >>> 7) <<< 7 = (rawEa.toNat / 128) * 128 := by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    rw [hmul, Nat.mod_eq_of_lt (by omega)] at hb
    omega

private theorem untagDataAddr_eq_of_aligned_canRead {m1 : Memory} (s2 : Arm64.State)
    (hva1 : UserVaMapped m1) {g : CacheLineSize} {rawEa : BitVec 64}
    (hcr : m1.canRead (rawEa &&& g.alignMask) g.bytes = true) :
    s2.untagDataAddr rawEa = rawEa := by
  have hb := AtomSep.va_bound_of_canRead hva1 (by cases g <;> decide) (by cases g <;> decide) hcr
  unfold Arm64.USER_VA_LIMIT at hb
  exact AtomSep.untagDataAddr_eq_of_lt_2_48 s2 (toNat_lt_2_48_of_aligned hb)

private theorem untagDataAddr_eq_of_aligned_canWrite {m1 : Memory} (s2 : Arm64.State)
    (hva1 : UserVaMapped m1) {g : CacheLineSize} {rawEa : BitVec 64}
    (hcw : m1.canWrite (rawEa &&& g.alignMask) g.bytes = true) :
    s2.untagDataAddr rawEa = rawEa := by
  have hb := AtomSep.va_bound_of_canWrite hva1 (by cases g <;> decide) (by cases g <;> decide) hcw
  unfold Arm64.USER_VA_LIMIT at hb
  exact AtomSep.untagDataAddr_eq_of_lt_2_48 s2 (toNat_lt_2_48_of_aligned hb)

private theorem execLdp_core
    {rwDom roDom : BitVec 64 → Bool} {w : Width} {signed : Bool} {sz : MemWidth} {sb : BitVec 64}
    {rt1 rt2 : Reg} {ea : BitVec 64} {wb : Option (Reg × BitVec 64)}
    {regs1 : RegFile} {vregs1 : VRegFile} {sp1 pc1 : BitVec 64} {ps1 : PState}
    {m1 m2 : Memory} {tp1 : BitVec 64} {fpsr1 fpcr1 : BitVec 32} {tbi2 dit1 dit2 : Bool}
    {ef1 ef2 : List Bool} {em1 em2 : Option ExclMonitor} {cpu1 : CpuProfile} {sve1 sve2 : SveState} {ic1 ic2 : BitVec 64 → ICacheState} {st1 : ExecStatus} {os1 os2 : LinuxOsState}
    (hva1 : UserVaMapped m1)
    (hmem : MemLocalAgree rwDom roDom m1 m2)
    (hr : (if (!(m1.canRead ea sz.bytes && m1.canRead (ea + sb) sz.bytes)) = true then
        (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).setStatus (.Exception "permission fault")
      else
        (((match wb with
            | some (b, nb) => (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).writeReg64 b nb
            | none => ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩).writeReg w rt1 (m1.readSized sz signed ea)).writeReg w rt2 (m1.readSized sz signed (ea + sb))).advancePC).status = .Running) :
    let s2 : Arm64.State := ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
    let ea2a := s2.untagDataAddr ea
    let ea2b := s2.untagDataAddr (ea + sb)
    SimStep rwDom roDom
      ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩
      s2
      (if (!(m1.canRead ea sz.bytes && m1.canRead (ea + sb) sz.bytes)) = true then
        (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).setStatus (.Exception "permission fault")
      else
        (((match wb with
            | some (b, nb) => (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).writeReg64 b nb
            | none => ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩).writeReg w rt1 (m1.readSized sz signed ea)).writeReg w rt2 (m1.readSized sz signed (ea + sb))).advancePC)
      (if (!(m2.canRead ea2a sz.bytes && m2.canRead ea2b sz.bytes)) = true then
        s2.setStatus (.Exception "permission fault")
      else
        (((match wb with
            | some (b, nb) => s2.writeReg64 b nb
            | none => s2).writeReg w rt1 (m2.readSized sz signed ea2a)).writeReg w rt2 (m2.readSized sz signed ea2b)).advancePC) := by
  dsimp only
  by_cases hcr : (!(m1.canRead ea sz.bytes && m1.canRead (ea + sb) sz.bytes)) = true
  · simp [hcr, CpuState.setStatus] at hr
  · have hcr_both : m1.canRead ea sz.bytes = true ∧ m1.canRead (ea + sb) sz.bytes = true := by
      cases h1 : m1.canRead ea sz.bytes <;> cases h2 : m1.canRead (ea + sb) sz.bytes <;> simp_all
    have hu1 := untagDataAddr_eq_of_canRead_other
      ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
      hva1 (by cases sz <;> decide) (by cases sz <;> decide) hcr_both.1
    have hu2 := untagDataAddr_eq_of_canRead_other
      ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
      hva1 (by cases sz <;> decide) (by cases sz <;> decide) hcr_both.2
    rw [hu1, hu2]
    obtain ⟨hcr2a, hrda⟩ := memLocalAgree_readSized hmem (signed := signed) hcr_both.1
    obtain ⟨hcr2b, hrdb⟩ := memLocalAgree_readSized hmem (signed := signed) hcr_both.2
    simp only [hcr_both.1, hcr_both.2, hcr2a, hcr2b, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hrda, hrdb]
    exact simStep_pure_noMem hmem
      (by cases wb <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by cases wb <;> rfl) (by cases wb <;> rfl) (by cases wb <;> rfl)
      (by cases wb <;> rfl) (by cases wb <;> rfl) (by cases wb <;> rfl)
      (by cases wb <;> rfl)

private theorem execLdp_local_agree
    {rwDom roDom : BitVec 64 → Bool} {w : Width} {signed : Bool} {rt1 rt2 : Reg} {addr : AddrMode}
    {regs1 : RegFile} {vregs1 : VRegFile} {sp1 pc1 : BitVec 64} {ps1 : PState}
    {m1 m2 : Memory} {tp1 : BitVec 64} {fpsr1 fpcr1 : BitVec 32} {tbi2 dit1 dit2 : Bool}
    {ef1 ef2 : List Bool} {em1 em2 : Option ExclMonitor} {cpu1 : CpuProfile} {sve1 sve2 : SveState} {ic1 ic2 : BitVec 64 → ICacheState} {st1 : ExecStatus} {os1 os2 : LinuxOsState}
    (hva1 : UserVaMapped m1)
    (hmem : MemLocalAgree rwDom roDom m1 m2)
    (hrun1' : (execLdp w signed rt1 rt2 addr
      ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩).status = .Running) :
    SimStep rwDom roDom
      ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩
      ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
      (execLdp w signed rt1 rt2 addr ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩)
      (execLdp w signed rt1 rt2 addr ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩) := by
  dsimp only [execLdp] at hrun1' ⊢
  by_cases hsp : (!checkAddrSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr) = true
  · simp [hsp, CpuState.setStatus] at hrun1'
  · have hsp2 : (!checkAddrSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ addr) = false := by
      simpa [checkAddrSPAligned, checkRegSPAligned, CpuState.spAligned] using hsp
    simp only [hsp, hsp2, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
    have heval_eq :
        evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ addr =
        evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr := by
      cases addr <;> rfl
    rw [heval_eq]
    generalize hev : evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr = p at hrun1' ⊢
    rcases p with ⟨ea, wb⟩
    dsimp only at hrun1' ⊢
    simp only [untagDataAddr_false] at hrun1' ⊢
    exact execLdp_core hva1 hmem hrun1'

private theorem execStp_core
    {rwDom roDom : BitVec 64 → Bool} {sz : MemWidth} {sb : BitVec 64}
    {rt1 rt2 : Reg} {ea : BitVec 64} {wb : Option (Reg × BitVec 64)}
    {regs1 : RegFile} {vregs1 : VRegFile} {sp1 pc1 : BitVec 64} {ps1 : PState}
    {m1 m2 : Memory} {tp1 : BitVec 64} {fpsr1 fpcr1 : BitVec 32} {tbi2 dit1 dit2 : Bool}
    {ef1 ef2 : List Bool} {em1 em2 : Option ExclMonitor} {cpu1 : CpuProfile} {sve1 sve2 : SveState} {ic1 ic2 : BitVec 64 → ICacheState} {st1 : ExecStatus} {os1 os2 : LinuxOsState}
    (hva1 : UserVaMapped m1)
    (hmem : MemLocalAgree rwDom roDom m1 m2)
    (hr : (if (!(m1.canWrite ea sz.bytes && m1.canWrite (ea + sb) sz.bytes)) = true then
        (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).setStatus (.Exception "permission fault")
      else
        (match wb with
          | some (b, nb) =>
            ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).storeMem
              ((m1.writeSized sz ea ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt1)).writeSized
                sz (ea + sb) ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt2))).writeReg64 b nb
          | none =>
            (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).storeMem
              ((m1.writeSized sz ea ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt1)).writeSized
                sz (ea + sb) ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt2))).advancePC).status = .Running) :
    let s2 : Arm64.State := ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
    let ea2a := s2.untagDataAddr ea
    let ea2b := s2.untagDataAddr (ea + sb)
    SimStep rwDom roDom
      ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩
      s2
      (if (!(m1.canWrite ea sz.bytes && m1.canWrite (ea + sb) sz.bytes)) = true then
        (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).setStatus (.Exception "permission fault")
      else
        (match wb with
          | some (b, nb) =>
            ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).storeMem
              ((m1.writeSized sz ea ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt1)).writeSized
                sz (ea + sb) ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt2))).writeReg64 b nb
          | none =>
            (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).storeMem
              ((m1.writeSized sz ea ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt1)).writeSized
                sz (ea + sb) ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt2))).advancePC)
      (if (!(m2.canWrite ea2a sz.bytes && m2.canWrite ea2b sz.bytes)) = true then
        s2.setStatus (.Exception "permission fault")
      else
        (match wb with
          | some (b, nb) =>
            (s2.storeMem
              ((m2.writeSized sz ea2a (s2.readReg64 rt1)).writeSized
                sz ea2b (s2.readReg64 rt2))).writeReg64 b nb
          | none =>
            s2.storeMem
              ((m2.writeSized sz ea2a (s2.readReg64 rt1)).writeSized
                sz ea2b (s2.readReg64 rt2))).advancePC) := by
  dsimp only
  by_cases hcw : (!(m1.canWrite ea sz.bytes && m1.canWrite (ea + sb) sz.bytes)) = true
  · simp [hcw, CpuState.setStatus] at hr
  · have hcw_both : m1.canWrite ea sz.bytes = true ∧ m1.canWrite (ea + sb) sz.bytes = true := by
      cases h1 : m1.canWrite ea sz.bytes <;> cases h2 : m1.canWrite (ea + sb) sz.bytes <;> simp_all
    have hu1 := untagDataAddr_eq_of_canWrite_other
      ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
      hva1 (by cases sz <;> decide) (by cases sz <;> decide) hcw_both.1
    have hu2 := untagDataAddr_eq_of_canWrite_other
      ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
      hva1 (by cases sz <;> decide) (by cases sz <;> decide) hcw_both.2
    rw [hu1, hu2]
    obtain ⟨hcw2a, hrwa⟩ := memLocalAgree_canWrite hmem hcw_both.1
    obtain ⟨hcw2b, hrwb⟩ := memLocalAgree_canWrite hmem hcw_both.2
    have hch := memWriteChain
      (memLocalAgree_writeSized hmem (sz := sz) hrwa ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt1))
      fun hm1 => memLocalAgree_writeSized hm1 (sz := sz) hrwb ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt2)
    have hv1 : (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg64 rt1 =
        (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt1 := by cases rt1 <;> rfl
    have hv2 : (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg64 rt2 =
        (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt2 := by cases rt2 <;> rfl
    simp only [hcw_both.1, hcw_both.2, hcw2a, hcw2b, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv1, hv2]
    exact ⟨by cases wb <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      by cases wb <;> exact hch.1, by cases wb <;> exact hch.2.1, by cases wb <;> exact hch.2.2,
      by cases wb <;> rfl, by cases wb <;> rfl, by cases wb <;> rfl, by cases wb <;> rfl,
      by cases wb <;> rfl⟩

private theorem execStp_local_agree
    {rwDom roDom : BitVec 64 → Bool} {w : Width} {rt1 rt2 : Reg} {addr : AddrMode}
    {regs1 : RegFile} {vregs1 : VRegFile} {sp1 pc1 : BitVec 64} {ps1 : PState}
    {m1 m2 : Memory} {tp1 : BitVec 64} {fpsr1 fpcr1 : BitVec 32} {tbi2 dit1 dit2 : Bool}
    {ef1 ef2 : List Bool} {em1 em2 : Option ExclMonitor} {cpu1 : CpuProfile} {sve1 sve2 : SveState} {ic1 ic2 : BitVec 64 → ICacheState} {st1 : ExecStatus} {os1 os2 : LinuxOsState}
    (hva1 : UserVaMapped m1)
    (hmem : MemLocalAgree rwDom roDom m1 m2)
    (hrun1' : (execStp w rt1 rt2 addr
      ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩).status = .Running) :
    SimStep rwDom roDom
      ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩
      ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
      (execStp w rt1 rt2 addr ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩)
      (execStp w rt1 rt2 addr ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩) := by
  dsimp only [execStp] at hrun1' ⊢
  by_cases hsp : (!checkAddrSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr) = true
  · simp [hsp, CpuState.setStatus] at hrun1'
  · have hsp2 : (!checkAddrSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ addr) = false := by
      simpa [checkAddrSPAligned, checkRegSPAligned, CpuState.spAligned] using hsp
    simp only [hsp, hsp2, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
    have heval_eq :
        evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ addr =
        evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr := by
      cases addr <;> rfl
    rw [heval_eq]
    generalize hev : evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr = p at hrun1' ⊢
    rcases p with ⟨ea, wb⟩
    dsimp only at hrun1' ⊢
    simp only [untagDataAddr_false] at hrun1' ⊢
    exact execStp_core hva1 hmem hrun1'

private theorem execCas_branch
    {rwDom roDom : BitVec 64 → Bool} {sz : MemWidth} {w : Width} {rs : Reg} {ea old val : BitVec 64}
    {cond : Bool}
    {regs1 : RegFile} {vregs1 : VRegFile} {sp1 pc1 : BitVec 64} {ps1 : PState}
    {m1 m2 : Memory} {tp1 : BitVec 64} {fpsr1 fpcr1 : BitVec 32} {tbi2 dit1 dit2 : Bool}
    {ef1 ef2 : List Bool} {em1 em2 : Option ExclMonitor} {cpu1 : CpuProfile} {sve1 sve2 : SveState} {ic1 ic2 : BitVec 64 → ICacheState} {st1 : ExecStatus} {os1 os2 : LinuxOsState}
    (hmem : MemLocalAgree rwDom roDom m1 m2)
    (hrw : ∀ i, i < sz.bytes → rwDom (ea + BitVec.ofNat 64 i) = true) :
    SimStep rwDom roDom
      ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩
      ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
      ((if cond = true then (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).storeMem (m1.writeSized sz ea val)
        else (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).clearExclMon).writeReg w rs old).advancePC
      ((if cond = true then (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).storeMem (m2.writeSized sz ea val)
        else (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).clearExclMon).writeReg w rs old).advancePC := by
  cases cond
  · exact simStep_pure_noMem hmem ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
  · obtain ⟨hm', hfr', hp'⟩ := memLocalAgree_writeSized hmem (sz := sz) hrw val
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hm', hfr', hp', rfl, rfl, rfl, rfl, rfl⟩

private theorem execCas_local_agree
    {rwDom roDom : BitVec 64 → Bool} {sz : MemWidth} {acq rel : Bool} {rs rn rt : Reg}
    {regs1 : RegFile} {vregs1 : VRegFile} {sp1 pc1 : BitVec 64} {ps1 : PState}
    {m1 m2 : Memory} {tp1 : BitVec 64} {fpsr1 fpcr1 : BitVec 32} {tbi2 dit1 dit2 : Bool}
    {ef1 ef2 : List Bool} {em1 em2 : Option ExclMonitor} {cpu1 : CpuProfile} {sve1 sve2 : SveState} {ic1 ic2 : BitVec 64 → ICacheState} {st1 : ExecStatus} {os1 os2 : LinuxOsState}
    (hva1 : UserVaMapped m1)
    (hmem : MemLocalAgree rwDom roDom m1 m2)
    (hrun1' : (execInstPure (.cas sz acq rel rs rn rt)
      ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩).status = .Running) :
    SimStep rwDom roDom
      ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩
      ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
      (execInstPure (.cas sz acq rel rs rn rt) ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩)
      (execInstPure (.cas sz acq rel rs rn rt) ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩) := by
  dsimp only [execInstPure] at hrun1' ⊢
  have hlse : (!cpu1.lse) = false := by
    cases h : cpu1.lse
    · simp [h, CpuState.setStatus] at hrun1'
    · rfl
  simp only [hlse, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
  by_cases hsp : (!checkRegSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ rn) = true
  · simp [hsp, CpuState.setStatus] at hrun1'
  · have hsp2 : (!checkRegSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ rn) = false := by
      simpa [checkRegSPAligned, CpuState.spAligned] using hsp
    simp only [hsp, hsp2, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
    have hea_eq : (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg64 rn =
        (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rn := by cases rn <;> rfl
    rw [hea_eq]
    generalize hea : (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rn = ea at hrun1' ⊢
    simp only [untagDataAddr_false] at hrun1' ⊢
    by_cases hal : (!sz.isAligned ea) = true
    · simp [hal, CpuState.setStatus] at hrun1'
    · simp only [hal, Bool.false_eq_true, ↓reduceIte] at hrun1'
      by_cases hcrw : (!(m1.canRead ea sz.bytes && m1.canWrite ea sz.bytes)) = true
      · simp [hcrw, CpuState.setStatus] at hrun1'
      · have h1 : m1.canRead ea sz.bytes = true ∧ m1.canWrite ea sz.bytes = true := by
          cases a : m1.canRead ea sz.bytes <;> cases b : m1.canWrite ea sz.bytes <;> simp_all
        have hu := untagDataAddr_eq_of_canRead_other
          ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
          hva1 (by cases sz <;> decide) (by cases sz <;> decide) h1.1
        rw [hu]
        obtain ⟨hcr2, hrd⟩ := memLocalAgree_readSized hmem (signed := false) h1.1
        obtain ⟨hcw2, hrw⟩ := memLocalAgree_canWrite hmem h1.2
        have hrs_eq : (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg64 rs =
            (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rs := by cases rs <;> rfl
        have hrt_eq : (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg64 rt =
            (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt := by cases rt <;> rfl
        simp only [hal, h1.1, h1.2, hcr2, hcw2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrd, hrs_eq, hrt_eq]
        exact execCas_branch hmem hrw

private theorem execLdpSimd_core
    {rwDom roDom : BitVec 64 → Bool} {sz : SimdMemSize} {sb : BitVec 64}
    {vt1 vt2 : VReg} {ea : BitVec 64} {wb : Option (Reg × BitVec 64)}
    {regs1 : RegFile} {vregs1 : VRegFile} {sp1 pc1 : BitVec 64} {ps1 : PState}
    {m1 m2 : Memory} {tp1 : BitVec 64} {fpsr1 fpcr1 : BitVec 32} {tbi2 dit1 dit2 : Bool}
    {ef1 ef2 : List Bool} {em1 em2 : Option ExclMonitor} {cpu1 : CpuProfile} {sve1 sve2 : SveState} {ic1 ic2 : BitVec 64 → ICacheState} {st1 : ExecStatus} {os1 os2 : LinuxOsState}
    (hva1 : UserVaMapped m1)
    (hmem : MemLocalAgree rwDom roDom m1 m2)
    (hr : (if (!(m1.canRead ea sz.bytes && m1.canRead (ea + sb) sz.bytes)) = true then
        (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).setStatus (.Exception "permission fault")
      else
        (((match wb with
            | some (b, nb) => (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).writeReg64 b nb
            | none => ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩).writeVReg128 vt1 (m1.readSimdSized sz ea)).writeVReg128 vt2 (m1.readSimdSized sz (ea + sb))).advancePC).status = .Running) :
    let s2 : Arm64.State := ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
    let ea2a := s2.untagDataAddr ea
    let ea2b := s2.untagDataAddr (ea + sb)
    SimStep rwDom roDom
      ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩
      s2
      (if (!(m1.canRead ea sz.bytes && m1.canRead (ea + sb) sz.bytes)) = true then
        (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).setStatus (.Exception "permission fault")
      else
        (((match wb with
            | some (b, nb) => (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).writeReg64 b nb
            | none => ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩).writeVReg128 vt1 (m1.readSimdSized sz ea)).writeVReg128 vt2 (m1.readSimdSized sz (ea + sb))).advancePC)
      (if (!(m2.canRead ea2a sz.bytes && m2.canRead ea2b sz.bytes)) = true then
        s2.setStatus (.Exception "permission fault")
      else
        (((match wb with
            | some (b, nb) => s2.writeReg64 b nb
            | none => s2).writeVReg128 vt1 (m2.readSimdSized sz ea2a)).writeVReg128 vt2 (m2.readSimdSized sz ea2b)).advancePC) := by
  dsimp only
  by_cases hcr : (!(m1.canRead ea sz.bytes && m1.canRead (ea + sb) sz.bytes)) = true
  · simp [hcr, CpuState.setStatus] at hr
  · have hcr_both : m1.canRead ea sz.bytes = true ∧ m1.canRead (ea + sb) sz.bytes = true := by
      cases h1 : m1.canRead ea sz.bytes <;> cases h2 : m1.canRead (ea + sb) sz.bytes <;> simp_all
    have hu1 := untagDataAddr_eq_of_canRead_other
      ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
      hva1 (by cases sz <;> decide) (by cases sz <;> decide) hcr_both.1
    have hu2 := untagDataAddr_eq_of_canRead_other
      ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
      hva1 (by cases sz <;> decide) (by cases sz <;> decide) hcr_both.2
    rw [hu1, hu2]
    obtain ⟨hcr2a, hrda⟩ := memLocalAgree_readSimdSized hmem hcr_both.1
    obtain ⟨hcr2b, hrdb⟩ := memLocalAgree_readSimdSized hmem hcr_both.2
    simp only [hcr_both.1, hcr_both.2, hcr2a, hcr2b, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrda, hrdb]
    exact simStep_pure_noMem hmem
      (by cases wb <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by cases wb <;> rfl) (by cases wb <;> rfl) (by cases wb <;> rfl)
      (by cases wb <;> rfl) (by cases wb <;> rfl) (by cases wb <;> rfl)
      (by cases wb <;> rfl)

private theorem execCasp_branch
    {rwDom roDom : BitVec 64 → Bool} {sz : MemWidth} {w : Width} {rs rs2 : Reg}
    {ea old1 old2 val1 val2 : BitVec 64} {cond : Bool}
    {regs1 : RegFile} {vregs1 : VRegFile} {sp1 pc1 : BitVec 64} {ps1 : PState}
    {m1 m2 : Memory} {tp1 : BitVec 64} {fpsr1 fpcr1 : BitVec 32} {tbi2 dit1 dit2 : Bool}
    {ef1 ef2 : List Bool} {em1 em2 : Option ExclMonitor} {cpu1 : CpuProfile} {sve1 sve2 : SveState} {ic1 ic2 : BitVec 64 → ICacheState} {st1 : ExecStatus} {os1 os2 : LinuxOsState}
    (hmem : MemLocalAgree rwDom roDom m1 m2)
    (hrw : ∀ i, i < 2 * sz.bytes → rwDom (ea + BitVec.ofNat 64 i) = true) :
    SimStep rwDom roDom
      ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩
      ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
      (((if cond = true then (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).storeMem
          ((m1.writeSized sz ea val1).writeSized sz (ea + BitVec.ofNat 64 sz.bytes) val2)
        else (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).clearExclMon).writeReg w rs old1).writeReg w rs2 old2).advancePC
      (((if cond = true then (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).storeMem
          ((m2.writeSized sz ea val1).writeSized sz (ea + BitVec.ofNat 64 sz.bytes) val2)
        else (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).clearExclMon).writeReg w rs old1).writeReg w rs2 old2).advancePC := by
  cases cond
  · exact simStep_pure_noMem hmem ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
  · have hch := memWriteChain
      (memLocalAgree_writeSized hmem (sz := sz) (fun i hi => hrw i (by omega)) val1)
      fun hm1 => memLocalAgree_writeSized hm1 (sz := sz) (fun i hi => by
        have e : ea + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 i = ea + BitVec.ofNat 64 (sz.bytes + i) := by bv_omega
        rw [e]; exact hrw (sz.bytes + i) (by omega)) val2
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hch.1, hch.2.1, hch.2.2, rfl, rfl, rfl, rfl, rfl⟩

private theorem execStpSimd_core
    {rwDom roDom : BitVec 64 → Bool} {sz : SimdMemSize} {sb : BitVec 64}
    {vt1 vt2 : VReg} {ea : BitVec 64} {wb : Option (Reg × BitVec 64)}
    {regs1 : RegFile} {vregs1 : VRegFile} {sp1 pc1 : BitVec 64} {ps1 : PState}
    {m1 m2 : Memory} {tp1 : BitVec 64} {fpsr1 fpcr1 : BitVec 32} {tbi2 dit1 dit2 : Bool}
    {ef1 ef2 : List Bool} {em1 em2 : Option ExclMonitor} {cpu1 : CpuProfile} {sve1 sve2 : SveState} {ic1 ic2 : BitVec 64 → ICacheState} {st1 : ExecStatus} {os1 os2 : LinuxOsState}
    (hva1 : UserVaMapped m1)
    (hmem : MemLocalAgree rwDom roDom m1 m2)
    (hr : (if (!(m1.canWrite ea sz.bytes && m1.canWrite (ea + sb) sz.bytes)) = true then
        (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).setStatus (.Exception "permission fault")
      else
        (match wb with
          | some (b, nb) =>
            ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).storeMem
              ((m1.writeSimdSized sz ea ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readVReg128 vt1)).writeSimdSized
                sz (ea + sb) ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readVReg128 vt2))).writeReg64 b nb
          | none =>
            (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).storeMem
              ((m1.writeSimdSized sz ea ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readVReg128 vt1)).writeSimdSized
                sz (ea + sb) ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readVReg128 vt2))).advancePC).status = .Running) :
    let s2 : Arm64.State := ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
    let ea2a := s2.untagDataAddr ea
    let ea2b := s2.untagDataAddr (ea + sb)
    SimStep rwDom roDom
      ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩
      s2
      (if (!(m1.canWrite ea sz.bytes && m1.canWrite (ea + sb) sz.bytes)) = true then
        (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).setStatus (.Exception "permission fault")
      else
        (match wb with
          | some (b, nb) =>
            ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).storeMem
              ((m1.writeSimdSized sz ea ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readVReg128 vt1)).writeSimdSized
                sz (ea + sb) ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readVReg128 vt2))).writeReg64 b nb
          | none =>
            (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).storeMem
              ((m1.writeSimdSized sz ea ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readVReg128 vt1)).writeSimdSized
                sz (ea + sb) ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readVReg128 vt2))).advancePC)
      (if (!(m2.canWrite ea2a sz.bytes && m2.canWrite ea2b sz.bytes)) = true then
        s2.setStatus (.Exception "permission fault")
      else
        (match wb with
          | some (b, nb) =>
            (s2.storeMem
              ((m2.writeSimdSized sz ea2a (s2.readVReg128 vt1)).writeSimdSized
                sz ea2b (s2.readVReg128 vt2))).writeReg64 b nb
          | none =>
            s2.storeMem
              ((m2.writeSimdSized sz ea2a (s2.readVReg128 vt1)).writeSimdSized
                sz ea2b (s2.readVReg128 vt2))).advancePC) := by
  dsimp only
  by_cases hcw : (!(m1.canWrite ea sz.bytes && m1.canWrite (ea + sb) sz.bytes)) = true
  · simp [hcw, CpuState.setStatus] at hr
  · have hcw_both : m1.canWrite ea sz.bytes = true ∧ m1.canWrite (ea + sb) sz.bytes = true := by
      cases h1 : m1.canWrite ea sz.bytes <;> cases h2 : m1.canWrite (ea + sb) sz.bytes <;> simp_all
    have hu1 := untagDataAddr_eq_of_canWrite_other
      ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
      hva1 (by cases sz <;> decide) (by cases sz <;> decide) hcw_both.1
    have hu2 := untagDataAddr_eq_of_canWrite_other
      ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
      hva1 (by cases sz <;> decide) (by cases sz <;> decide) hcw_both.2
    rw [hu1, hu2]
    obtain ⟨hcw2a, hrwa⟩ := memLocalAgree_canWrite hmem hcw_both.1
    obtain ⟨hcw2b, hrwb⟩ := memLocalAgree_canWrite hmem hcw_both.2
    have hch := memWriteChain
      (memLocalAgree_writeSimdSized hmem hrwa (vregs1.read vt1))
      fun hm1 => memLocalAgree_writeSimdSized hm1 hrwb (vregs1.read vt2)
    simp only [hcw_both.1, hcw_both.2, hcw2a, hcw2b, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpuState.readVReg128]
    exact ⟨by cases wb <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      by cases wb <;> exact hch.1, by cases wb <;> exact hch.2.1, by cases wb <;> exact hch.2.2,
      by cases wb <;> rfl, by cases wb <;> rfl, by cases wb <;> rfl, by cases wb <;> rfl,
      by cases wb <;> rfl⟩

private def isSimdMemInstr : Instr → Bool
  | .ldrSimd .. | .ldrSimdLit .. | .strSimd .. | .ldpSimd .. | .stpSimd ..
  | .ldnpSimd .. | .stnpSimd .. | .dcZva .. => true
  | _ => false

private theorem execInstPure_simdMem_agree
    {rwDom roDom : BitVec 64 → Bool} {inst : Instr}
    {regs1 : RegFile} {vregs1 : VRegFile} {sp1 pc1 : BitVec 64} {ps1 : PState}
    {m1 m2 : Memory} {tp1 : BitVec 64} {fpsr1 fpcr1 : BitVec 32} {tbi2 dit1 dit2 : Bool}
    {ef1 ef2 : List Bool} {em1 em2 : Option ExclMonitor} {cpu1 : CpuProfile} {sve1 sve2 : SveState} {ic1 ic2 : BitVec 64 → ICacheState} {st1 : ExecStatus} {os1 os2 : LinuxOsState}
    (hkind : isSimdMemInstr inst = true)
    (hva1 : UserVaMapped m1)
    (hmem : MemLocalAgree rwDom roDom m1 m2)
    (hrun1' : (execInstPure inst ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩).status = .Running) :
    SimStep rwDom roDom
      ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩
      ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
      (execInstPure inst ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩)
      (execInstPure inst ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩) := by
  cases inst with
  | ldrSimd sz vt addr =>
    dsimp only [execInstPure] at hrun1' ⊢
    by_cases hsp : (!checkAddrSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr) = true
    · simp [hsp, CpuState.setStatus] at hrun1'
    · have hsp2 : (!checkAddrSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ addr) = false := by
        simpa [checkAddrSPAligned, checkRegSPAligned, CpuState.spAligned] using hsp
      simp only [hsp, hsp2, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
      have heval_eq :
          evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ addr =
          evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr := by cases addr <;> rfl
      rw [heval_eq]
      generalize hev : evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr = p at hrun1' ⊢
      rcases p with ⟨ea, wb⟩
      simp only [untagDataAddr_false] at hrun1' ⊢
      by_cases hcr : (!m1.canRead ea sz.bytes) = true
      · simp [hcr, CpuState.setStatus] at hrun1'
      · have hcr1 : m1.canRead ea sz.bytes = true := by cases h : m1.canRead ea sz.bytes <;> simp_all
        have hu := untagDataAddr_eq_of_canRead_other
          ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
          hva1 (by cases sz <;> decide) (by cases sz <;> decide) hcr1
        rw [hu]
        obtain ⟨hcr2, hrd⟩ := memLocalAgree_readSimdSized hmem hcr1
        simp only [hcr1, hcr2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrd]
        exact simStep_pure_noMem hmem
          (by cases wb <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          (by cases wb <;> rfl) (by cases wb <;> rfl) (by cases wb <;> rfl)
          (by cases wb <;> rfl) (by cases wb <;> rfl) (by cases wb <;> rfl)
          (by cases wb <;> rfl)
  | ldrSimdLit sz vt offset =>
    dsimp only [execInstPure] at hrun1' ⊢
    simp only [untagDataAddr_false] at hrun1' ⊢
    by_cases hcr : (!m1.canRead (pc1 + offset) sz.bytes) = true
    · simp [hcr, CpuState.setStatus] at hrun1'
    · have hcr1 : m1.canRead (pc1 + offset) sz.bytes = true := by cases h : m1.canRead (pc1 + offset) sz.bytes <;> simp_all
      have hu := untagDataAddr_eq_of_canRead_other
        ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
        hva1 (by cases sz <;> decide) (by cases sz <;> decide) hcr1
      rw [hu]
      obtain ⟨hcr2, hrd⟩ := memLocalAgree_readSimdSized hmem hcr1
      simp only [hcr1, hcr2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrd]
      exact simStep_pure_noMem hmem ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
  | strSimd sz vt addr =>
    dsimp only [execInstPure] at hrun1' ⊢
    by_cases hsp : (!checkAddrSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr) = true
    · simp [hsp, CpuState.setStatus] at hrun1'
    · have hsp2 : (!checkAddrSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ addr) = false := by
        simpa [checkAddrSPAligned, checkRegSPAligned, CpuState.spAligned] using hsp
      simp only [hsp, hsp2, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
      have heval_eq :
          evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ addr =
          evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr := by cases addr <;> rfl
      rw [heval_eq]
      generalize hev : evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr = p at hrun1' ⊢
      rcases p with ⟨ea, wb⟩
      simp only [untagDataAddr_false] at hrun1' ⊢
      by_cases hcw : (!m1.canWrite ea sz.bytes) = true
      · simp [hcw, CpuState.setStatus] at hrun1'
      · have hcw1 : m1.canWrite ea sz.bytes = true := by cases h : m1.canWrite ea sz.bytes <;> simp_all
        have hu := untagDataAddr_eq_of_canWrite_other
          ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
          hva1 (by cases sz <;> decide) (by cases sz <;> decide) hcw1
        rw [hu]
        obtain ⟨hcw2, hrw⟩ := memLocalAgree_canWrite hmem hcw1
        obtain ⟨hm', hfr', hp'⟩ := memLocalAgree_writeSimdSized hmem hrw (vregs1.read vt)
        simp only [hcw1, hcw2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpuState.readVReg128]
        exact ⟨by cases wb <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          by cases wb <;> exact hm', by cases wb <;> exact hfr', by cases wb <;> exact hp',
          by cases wb <;> rfl, by cases wb <;> rfl, by cases wb <;> rfl, by cases wb <;> rfl,
          by cases wb <;> rfl⟩
  | ldpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure] at hrun1' ⊢
    by_cases hsp : (!checkAddrSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr) = true
    · simp [hsp, CpuState.setStatus] at hrun1'
    · have hsp2 : (!checkAddrSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ addr) = false := by
        simpa [checkAddrSPAligned, checkRegSPAligned, CpuState.spAligned] using hsp
      simp only [hsp, hsp2, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
      have heval_eq :
          evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ addr =
          evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr := by cases addr <;> rfl
      rw [heval_eq]
      generalize hev : evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr = p at hrun1' ⊢
      rcases p with ⟨ea, wb⟩
      dsimp only at hrun1' ⊢
      simp only [untagDataAddr_false] at hrun1' ⊢
      exact execLdpSimd_core hva1 hmem hrun1'
  | stpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure] at hrun1' ⊢
    by_cases hsp : (!checkAddrSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr) = true
    · simp [hsp, CpuState.setStatus] at hrun1'
    · have hsp2 : (!checkAddrSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ addr) = false := by
        simpa [checkAddrSPAligned, checkRegSPAligned, CpuState.spAligned] using hsp
      simp only [hsp, hsp2, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
      have heval_eq :
          evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ addr =
          evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr := by cases addr <;> rfl
      rw [heval_eq]
      generalize hev : evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr = p at hrun1' ⊢
      rcases p with ⟨ea, wb⟩
      dsimp only at hrun1' ⊢
      simp only [untagDataAddr_false] at hrun1' ⊢
      exact execStpSimd_core hva1 hmem hrun1'
  | ldnpSimd sz vt1 vt2 rn offset =>
    dsimp only [execInstPure] at hrun1' ⊢
    by_cases hsp : (!checkRegSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ rn) = true
    · simp [hsp, CpuState.setStatus] at hrun1'
    · have hsp2 : (!checkRegSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ rn) = false := by
        simpa [checkRegSPAligned, CpuState.spAligned] using hsp
      simp only [hsp, hsp2, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
      have hea_eq : (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg64 rn =
          (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rn := by cases rn <;> rfl
      rw [hea_eq]
      generalize hea : (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rn + offset = ea at hrun1' ⊢
      simp only [untagDataAddr_false] at hrun1' ⊢
      by_cases hcr : (!(m1.canRead ea sz.bytes && m1.canRead (ea + BitVec.ofNat 64 sz.bytes) sz.bytes)) = true
      · simp [hcr, CpuState.setStatus] at hrun1'
      · have hcr_both : m1.canRead ea sz.bytes = true ∧ m1.canRead (ea + BitVec.ofNat 64 sz.bytes) sz.bytes = true := by
          cases h1 : m1.canRead ea sz.bytes <;> cases h2 : m1.canRead (ea + BitVec.ofNat 64 sz.bytes) sz.bytes <;> simp_all
        have hu1 := untagDataAddr_eq_of_canRead_other
          ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
          hva1 (by cases sz <;> decide) (by cases sz <;> decide) hcr_both.1
        have hu2 := untagDataAddr_eq_of_canRead_other
          ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
          hva1 (by cases sz <;> decide) (by cases sz <;> decide) hcr_both.2
        rw [hu1, hu2]
        obtain ⟨hcr2a, hrda⟩ := memLocalAgree_readSimdSized hmem hcr_both.1
        obtain ⟨hcr2b, hrdb⟩ := memLocalAgree_readSimdSized hmem hcr_both.2
        simp only [hcr_both.1, hcr_both.2, hcr2a, hcr2b, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrda, hrdb]
        exact simStep_pure_noMem hmem ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
  | stnpSimd sz vt1 vt2 rn offset =>
    dsimp only [execInstPure] at hrun1' ⊢
    by_cases hsp : (!checkRegSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ rn) = true
    · simp [hsp, CpuState.setStatus] at hrun1'
    · have hsp2 : (!checkRegSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ rn) = false := by
        simpa [checkRegSPAligned, CpuState.spAligned] using hsp
      simp only [hsp, hsp2, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
      have hea_eq : (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg64 rn =
          (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rn := by cases rn <;> rfl
      rw [hea_eq]
      generalize hea : (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rn + offset = ea at hrun1' ⊢
      simp only [untagDataAddr_false] at hrun1' ⊢
      by_cases hcw : (!(m1.canWrite ea sz.bytes && m1.canWrite (ea + BitVec.ofNat 64 sz.bytes) sz.bytes)) = true
      · simp [hcw, CpuState.setStatus] at hrun1'
      · have hcw_both : m1.canWrite ea sz.bytes = true ∧ m1.canWrite (ea + BitVec.ofNat 64 sz.bytes) sz.bytes = true := by
          cases h1 : m1.canWrite ea sz.bytes <;> cases h2 : m1.canWrite (ea + BitVec.ofNat 64 sz.bytes) sz.bytes <;> simp_all
        have hu1 := untagDataAddr_eq_of_canWrite_other
          ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
          hva1 (by cases sz <;> decide) (by cases sz <;> decide) hcw_both.1
        have hu2 := untagDataAddr_eq_of_canWrite_other
          ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
          hva1 (by cases sz <;> decide) (by cases sz <;> decide) hcw_both.2
        rw [hu1, hu2]
        obtain ⟨hcw2a, hrwa⟩ := memLocalAgree_canWrite hmem hcw_both.1
        obtain ⟨hcw2b, hrwb⟩ := memLocalAgree_canWrite hmem hcw_both.2
        have hch := memWriteChain
          (memLocalAgree_writeSimdSized hmem hrwa (vregs1.read vt1))
          fun hm1 => memLocalAgree_writeSimdSized hm1 hrwb (vregs1.read vt2)
        simp only [hcw_both.1, hcw_both.2, hcw2a, hcw2b, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpuState.readVReg128]
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hch.1, hch.2.1, hch.2.2, rfl, rfl, rfl, rfl, rfl⟩
  | dcZva rt =>
    dsimp only [execInstPure, CpuState.zvaGranule] at hrun1' ⊢
    have hea_eq : (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg64 rt =
        (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt := by cases rt <;> rfl
    rw [hea_eq]
    generalize hraw : (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt = rawEa at hrun1' ⊢
    simp only [untagDataAddr_false] at hrun1' ⊢
    by_cases hcw : (!m1.canWrite (rawEa &&& cpu1.zvaGranule.alignMask) cpu1.zvaGranule.bytes) = true
    · simp only [hcw, ↓reduceIte, CpuState.setStatus] at hrun1'; cases hrun1'
    · have hcw1 : m1.canWrite (rawEa &&& cpu1.zvaGranule.alignMask) cpu1.zvaGranule.bytes = true := by
        cases h : m1.canWrite (rawEa &&& cpu1.zvaGranule.alignMask) cpu1.zvaGranule.bytes <;> simp_all
      have hu := untagDataAddr_eq_of_aligned_canWrite
        ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
        hva1 hcw1
      rw [hu]
      obtain ⟨hcw2, hrw⟩ := memLocalAgree_canWrite hmem hcw1
      simp only [hcw1, hcw2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hch := memLocalAgree_dcZva hmem hrw
      generalize simdStoreRegs .Q128 (fun _ => 0#128) cpu1.zvaGranule.quads 0#5 (rawEa &&& cpu1.zvaGranule.alignMask) m1 = m1' at hch ⊢
      generalize simdStoreRegs .Q128 (fun _ => 0#128) cpu1.zvaGranule.quads 0#5 (rawEa &&& cpu1.zvaGranule.alignMask) m2 = m2' at hch ⊢
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hch.1, hch.2.1, hch.2.2, rfl, rfl, rfl, rfl, rfl⟩
  | _ => simp [isSimdMemInstr] at hkind

private theorem execInstPure_local_agree
    {rwDom roDom : BitVec 64 → Bool} {inst : Instr} {s1 s2 : Arm64.State}
    (hpure : isPureSeqInstr inst = true)
    (hcpu : SameCpu s1 s2)
    (hmem : MemLocalAgree rwDom roDom s1.mem s2.mem)
    (hva1 : UserVaMapped s1.mem)
    (htbi1 : s1.tbi0 = false)
    (hrun1' : (execInstPure inst s1).status = .Running) :
    SimStep rwDom roDom s1 s2 (execInstPure inst s1) (execInstPure inst s2) := by
  have hos2 : (execInstPure inst s2).os = s2.os := AtomSep.Effects.execInstPure_os_eq inst s2
  have hef2 : (execInstPure inst s2).exclFails = s2.exclFails :=
    AtomSep.Effects.execInstPure_exclFails_eq (by cases inst <;> simp_all [isPureSeqInstr, AtomSep.Effects.isStxrInstr]) s2
  have hdit2 : (execInstPure inst s2).dit = s2.dit :=
    AtomSep.Effects.execInstPure_dit_eq (by
      cases inst with
      | msrDitImm _ => simp [isPureSeqInstr] at hpure
      | sysReg isRead sysreg _ =>
        cases isRead
        · by_cases h : sysreg = 0x5a15#15
          · subst h; simp [isPureSeqInstr] at hpure
          · simp [AtomSep.Effects.isMsrDitInstr, h]
        · rfl
      | _ => rfl) s2
  rcases s1 with ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, tbi1, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩
  rcases s2 with ⟨regs2, vregs2, sp2, pc2, ps2, m2, tp2, fpsr2, fpcr2, tbi2, dit2, ef2, em2, cpu2, sve2, ic2, st2, os2⟩
  rcases hcpu with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hmem hva1 htbi1
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 htbi1
  by_cases hnm : isPureNoMemInstr inst = true
  · have hres := execInstPure_pureNoMem_agree (regs1 := regs1) (vregs1 := vregs1) (sp1 := sp1)
      (pc1 := pc1) (ps1 := ps1) (m1 := m1) (m2 := m2) (tp1 := tp1) (fpsr1 := fpsr1) (fpcr1 := fpcr1)
      (tbi1 := false) (tbi2 := tbi2) (dit1 := dit1) (dit2 := dit2) (ef1 := ef1) (ef2 := ef2)
      (em1 := em1) (em2 := em2) (cpu1 := cpu1)
      (sve1 := sve1) (sve2 := sve2) (ic1 := ic1) (ic2 := ic2) (st1 := st1) (os1 := os1) (os2 := os2) hnm
    exact simStep_pure_noMem hmem hres.1 hres.2.1 hres.2.2.1 hres.2.2.2.1 hdit2 hos2 hef2 hres.2.2.2.2
  have finishPure : ∀ (s1' s2' : Arm64.State),
      PureNoMemRes m1 m2 tp1 false s1' s2' →
      s2'.dit = dit2 → s2'.os = os2 → s2'.exclFails = ef2 →
      SimStep rwDom roDom
        ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩
        ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
        s1' s2' := fun _ _ h hdit hos hef =>
    simStep_pure_noMem hmem h.1 h.2.1 h.2.2.1 h.2.2.2.1 hdit hos hef h.2.2.2.2
  cases inst with
  -- Traps (contradicts hrun1')
  | udf _ => simp [execInstPure, CpuState.setStatus] at hrun1'
  | system isHalt imm =>
    cases isHalt
    · simp [execInstPure, CpuState.setStatus] at hrun1'
    · by_cases h1 : imm == 1#16 <;> simp [execInstPure, CpuState.setStatus] at hrun1'
  -- System registers (excluding MSR TPIDR_EL0, MSR FPCR, and MRS/MSR DIT)
  | sysReg isRead sysreg rt =>
    dsimp only [isPureSeqInstr] at hpure
    have hnot_dit : (sysreg == 0x5a15#15) = false := by
      cases h : (sysreg == 0x5a15#15) with
      | false => rfl
      | true =>
        have heq : sysreg = 0x5a15#15 := beq_iff_eq.mp h
        subst heq; simp at hpure
    have hnot_msr_tp : isRead = false → (sysreg == 0x5e82#15) = false := by
      intro hf; subst hf
      cases h : (sysreg == 0x5e82#15) with
      | false => rfl
      | true =>
        have heq : sysreg = 0x5e82#15 := beq_iff_eq.mp h
        subst heq; simp at hpure
    have hnot_msr_fpcr : isRead = false → (sysreg == 0x5a20#15) = false := by
      intro hf; subst hf
      cases h : (sysreg == 0x5a20#15) with
      | false => rfl
      | true =>
        have heq : sysreg = 0x5a20#15 := beq_iff_eq.mp h
        subst heq; simp at hpure
    refine finishPure _ _ ?_ hdit2 hos2 hef2
    cases isRead with
    | true =>
      dsimp only [execInstPure]
      simp only [hnot_dit, Bool.false_eq_true, ↓reduceIte]
      repeat' first
        | apply pureNoMemRes_ite
        | exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    | false =>
      have hnt := hnot_msr_tp rfl
      have hnf := hnot_msr_fpcr rfl
      dsimp only [execInstPure]
      simp only [hnot_dit, hnt, hnf, Bool.false_eq_true, ↓reduceIte]
      repeat' first
        | apply pureNoMemRes_ite
        | exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  -- Memory loads (GPR)
  | ldr w sz signed rt addr =>
    dsimp only [execInstPure, execLdr] at hrun1' ⊢
    by_cases hsp : (!checkAddrSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr) = true
    · simp [hsp, CpuState.setStatus] at hrun1'
    · have hsp2 : (!checkAddrSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ addr) = false := by
        simpa [checkAddrSPAligned, checkRegSPAligned, CpuState.spAligned] using hsp
      simp only [hsp, hsp2, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
      have heval_eq :
          evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ addr =
          evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr := by
        cases addr <;> rfl
      rw [heval_eq]
      generalize hev : evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr = p at hrun1' ⊢
      rcases p with ⟨ea, wb⟩
      simp only [untagDataAddr_false] at hrun1' ⊢
      by_cases hcr : (!m1.canRead ea sz.bytes) = true
      · simp [hcr, CpuState.setStatus] at hrun1'
      · have hcr1 : m1.canRead ea sz.bytes = true := by cases h : m1.canRead ea sz.bytes <;> simp_all
        have hu := untagDataAddr_eq_of_canRead_other
          ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
          hva1 (by cases sz <;> decide) (by cases sz <;> decide) hcr1
        rw [hu]
        obtain ⟨hcr2, hrd⟩ := memLocalAgree_readSized hmem (signed := signed) hcr1
        simp only [hcr1, hcr2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrd]
        exact simStep_pure_noMem hmem
          (by cases wb <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          (by cases wb <;> rfl) (by cases wb <;> rfl) (by cases wb <;> rfl)
          (by cases wb <;> rfl) (by cases wb <;> rfl) (by cases wb <;> rfl)
          (by cases wb <;> rfl)
  | ldrLit w signed rt offset =>
    cases w <;> cases signed
    · dsimp only [execInstPure, execLdrLit] at hrun1' ⊢
      simp only [untagDataAddr_false, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
      by_cases hcr : (!m1.canRead (pc1 + offset) MemWidth.W32.bytes) = true
      · simp [hcr, CpuState.setStatus] at hrun1'
      · have hcr1 : m1.canRead (pc1 + offset) MemWidth.W32.bytes = true := by cases h : m1.canRead (pc1 + offset) MemWidth.W32.bytes <;> simp_all
        have hu := untagDataAddr_eq_of_canRead_other
          ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
          hva1 (by decide) (by decide) hcr1
        rw [hu]
        obtain ⟨hcr2, hrd⟩ := memLocalAgree_readSized hmem (sz := .W32) (signed := false) hcr1
        simp only [hcr1, hcr2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrd]
        exact simStep_pure_noMem hmem ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
    · dsimp only [execInstPure, execLdrLit] at hrun1' ⊢
      simp only [untagDataAddr_false, ↓reduceIte] at hrun1' ⊢
      by_cases hcr : (!m1.canRead (pc1 + offset) MemWidth.W32.bytes) = true
      · simp [hcr, CpuState.setStatus] at hrun1'
      · have hcr1 : m1.canRead (pc1 + offset) MemWidth.W32.bytes = true := by cases h : m1.canRead (pc1 + offset) MemWidth.W32.bytes <;> simp_all
        have hu := untagDataAddr_eq_of_canRead_other
          ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
          hva1 (by decide) (by decide) hcr1
        rw [hu]
        obtain ⟨hcr2, hrd⟩ := memLocalAgree_readSized hmem (sz := .W32) (signed := true) hcr1
        simp only [hcr1, hcr2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrd]
        exact simStep_pure_noMem hmem ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
    · dsimp only [execInstPure, execLdrLit] at hrun1' ⊢
      simp only [untagDataAddr_false, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
      by_cases hcr : (!m1.canRead (pc1 + offset) MemWidth.X64.bytes) = true
      · simp [hcr, CpuState.setStatus] at hrun1'
      · have hcr1 : m1.canRead (pc1 + offset) MemWidth.X64.bytes = true := by cases h : m1.canRead (pc1 + offset) MemWidth.X64.bytes <;> simp_all
        have hu := untagDataAddr_eq_of_canRead_other
          ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
          hva1 (by decide) (by decide) hcr1
        rw [hu]
        obtain ⟨hcr2, hrd⟩ := memLocalAgree_readSized hmem (sz := .X64) (signed := false) hcr1
        simp only [hcr1, hcr2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrd]
        exact simStep_pure_noMem hmem ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
    · dsimp only [execInstPure, execLdrLit] at hrun1' ⊢
      simp only [untagDataAddr_false, ↓reduceIte] at hrun1' ⊢
      by_cases hcr : (!m1.canRead (pc1 + offset) MemWidth.W32.bytes) = true
      · simp [hcr, CpuState.setStatus] at hrun1'
      · have hcr1 : m1.canRead (pc1 + offset) MemWidth.W32.bytes = true := by cases h : m1.canRead (pc1 + offset) MemWidth.W32.bytes <;> simp_all
        have hu := untagDataAddr_eq_of_canRead_other
          ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
          hva1 (by decide) (by decide) hcr1
        rw [hu]
        obtain ⟨hcr2, hrd⟩ := memLocalAgree_readSized hmem (sz := .W32) (signed := true) hcr1
        simp only [hcr1, hcr2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrd]
        exact simStep_pure_noMem hmem ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
  | ldp w signed rt1 rt2 addr =>
    exact execLdp_local_agree hva1 hmem hrun1'
  | ldnp sz rn rt1 rt2 offset =>
    exact execLdp_local_agree hva1 hmem hrun1'
  -- Memory stores (GPR)
  | str sz rt addr =>
    dsimp only [execInstPure, execStr] at hrun1' ⊢
    by_cases hsp : (!checkAddrSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr) = true
    · simp [hsp, CpuState.setStatus] at hrun1'
    · have hsp2 : (!checkAddrSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ addr) = false := by
        simpa [checkAddrSPAligned, checkRegSPAligned, CpuState.spAligned] using hsp
      simp only [hsp, hsp2, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
      have heval_eq :
          evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ addr =
          evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr := by
        cases addr <;> rfl
      rw [heval_eq]
      generalize hev : evalAddrMode ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ addr = p at hrun1' ⊢
      rcases p with ⟨ea, wb⟩
      simp only [untagDataAddr_false] at hrun1' ⊢
      by_cases hcw : (!m1.canWrite ea sz.bytes) = true
      · simp [hcw, CpuState.setStatus] at hrun1'
      · have hcw1 : m1.canWrite ea sz.bytes = true := by cases h : m1.canWrite ea sz.bytes <;> simp_all
        have hu := untagDataAddr_eq_of_canWrite_other
          ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
          hva1 (by cases sz <;> decide) (by cases sz <;> decide) hcw1
        rw [hu]
        obtain ⟨hcw2, hrw⟩ := memLocalAgree_canWrite hmem hcw1
        obtain ⟨hm', hfr', hp'⟩ := memLocalAgree_writeSized hmem hrw
          ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt)
        simp only [hcw1, hcw2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hval_eq : (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg64 rt =
            (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt := by
          cases rt <;> rfl
        rw [hval_eq]
        exact ⟨by cases wb <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          by cases wb <;> exact hm', by cases wb <;> exact hfr', by cases wb <;> exact hp',
          by cases wb <;> rfl, by cases wb <;> rfl, by cases wb <;> rfl, by cases wb <;> rfl,
          by cases wb <;> rfl⟩
  | stp w rt1 rt2 addr =>
    exact execStp_local_agree hva1 hmem hrun1'
  | stnp sz rn rt1 rt2 offset =>
    exact execStp_local_agree hva1 hmem hrun1'
  -- Ordered loads/stores & LSE atomics & exclusive loads
  | ldarStlr sz isLoad rn rt =>
    dsimp only [execInstPure] at hrun1' ⊢
    by_cases hsp : (!checkRegSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ rn) = true
    · simp [hsp, CpuState.setStatus] at hrun1'
    · have hsp2 : (!checkRegSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ rn) = false := by
        simpa [checkRegSPAligned, CpuState.spAligned] using hsp
      simp only [hsp, hsp2, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
      have hea_eq : (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg64 rn =
          (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rn := by cases rn <;> rfl
      rw [hea_eq]
      generalize hea : (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rn = ea at hrun1' ⊢
      simp only [untagDataAddr_false] at hrun1' ⊢
      by_cases hal : (!sz.isAligned ea) = true
      · simp [hal, CpuState.setStatus] at hrun1'
      · simp only [hal, Bool.false_eq_true, ↓reduceIte] at hrun1'
        cases isLoad with
        | true =>
          by_cases hcr : (!m1.canRead ea sz.bytes) = true
          · simp [hcr, CpuState.setStatus] at hrun1'
          · have hcr1 : m1.canRead ea sz.bytes = true := by cases h : m1.canRead ea sz.bytes <;> simp_all
            have hu := untagDataAddr_eq_of_canRead_other
              ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
              hva1 (by cases sz <;> decide) (by cases sz <;> decide) hcr1
            rw [hu]
            obtain ⟨hcr2, hrd⟩ := memLocalAgree_readSized hmem (signed := false) hcr1
            simp only [hal, hcr1, hcr2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrd]
            exact simStep_pure_noMem hmem ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
        | false =>
          by_cases hcw : (!m1.canWrite ea sz.bytes) = true
          · simp [hcw, CpuState.setStatus] at hrun1'
          · have hcw1 : m1.canWrite ea sz.bytes = true := by cases h : m1.canWrite ea sz.bytes <;> simp_all
            have hu := untagDataAddr_eq_of_canWrite_other
              ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
              hva1 (by cases sz <;> decide) (by cases sz <;> decide) hcw1
            rw [hu]
            obtain ⟨hcw2, hrw⟩ := memLocalAgree_canWrite hmem hcw1
            have hvt : (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg64 rt =
                (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt := by cases rt <;> rfl
            obtain ⟨hm', hfr', hp'⟩ := memLocalAgree_writeSized hmem hrw
              ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt)
            simp only [hal, hcw1, hcw2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hvt]
            exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hm', hfr', hp', rfl, rfl, rfl, rfl, rfl⟩
  | ldxr _ _ _ _ => simp [isPureSeqInstr] at hpure
  | ldxp _ _ _ _ _ => simp [isPureSeqInstr] at hpure
  | cas sz _acq _rel rs rn rt =>
    exact execCas_local_agree hva1 hmem hrun1'
  | casp sz _acq _rel rs rs2 rn rt rt2 =>
    dsimp only [execInstPure] at hrun1' ⊢
    have hlse : (!cpu1.lse) = false := by
      cases h : cpu1.lse
      · simp [h, CpuState.setStatus] at hrun1'
      · rfl
    simp only [hlse, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
    by_cases hsp : (!checkRegSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ rn) = true
    · simp [hsp, CpuState.setStatus] at hrun1'
    · have hsp2 : (!checkRegSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ rn) = false := by
        simpa [checkRegSPAligned, CpuState.spAligned] using hsp
      simp only [hsp, hsp2, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
      have hea_eq : (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg64 rn =
          (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rn := by cases rn <;> rfl
      rw [hea_eq]
      generalize hea : (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rn = ea at hrun1' ⊢
      simp only [untagDataAddr_false] at hrun1' ⊢
      by_cases hal : ((ea &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) != 0#64) = true
      · simp [hal, CpuState.setStatus] at hrun1'
      · simp only [hal, Bool.false_eq_true, ↓reduceIte] at hrun1'
        by_cases hcrw : (!(m1.canRead ea (2 * sz.bytes) && m1.canWrite ea (2 * sz.bytes))) = true
        · simp [hcrw, CpuState.setStatus] at hrun1'
        · have h1 : m1.canRead ea (2 * sz.bytes) = true ∧ m1.canWrite ea (2 * sz.bytes) = true := by
            cases a : m1.canRead ea (2 * sz.bytes) <;> cases b : m1.canWrite ea (2 * sz.bytes) <;> simp_all
          have hu := untagDataAddr_eq_of_canRead_other
            ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
            hva1 (by cases sz <;> decide) (by cases sz <;> decide) h1.1
          rw [hu]
          obtain ⟨hcr2, _⟩ := memLocalAgree_canRead hmem h1.1
          obtain ⟨hcw2, hrw⟩ := memLocalAgree_canWrite hmem h1.2
          have hsplit_cr : m1.canRead ea sz.bytes = true ∧ m1.canRead (ea + BitVec.ofNat 64 sz.bytes) sz.bytes = true := by
            have h := h1.1; unfold Mem.canRead at h ⊢; simp only [Bool.and_eq_true] at h ⊢
            have ha1 : ∀ n1 n2 a, m1.allPerm (·.r) a (n1 + n2) = true → m1.allPerm (·.r) a n1 = true ∧ m1.allPerm (·.r) (a + BitVec.ofNat 64 n1) n2 = true := by
              intro n1 n2; induction n1 with
              | zero => intro a hh; exact ⟨rfl, by simpa using hh⟩
              | succ k ih =>
                intro a hh; simp only [Nat.succ_add, Mem.allPerm, Bool.and_eq_true] at hh ⊢
                have ⟨p1, p2⟩ := ih (a + 1#64) hh.2
                have e : a + BitVec.ofNat 64 (k + 1) = a + 1#64 + BitVec.ofNat 64 k := by bv_omega
                exact ⟨⟨hh.1, p1⟩, by rw [e]; exact p2⟩
            have hm1 : ∀ n1 n2 a, m1.allMetaReadable a (n1 + n2) = true → m1.allMetaReadable a n1 = true ∧ m1.allMetaReadable (a + BitVec.ofNat 64 n1) n2 = true := by
              intro n1 n2; induction n1 with
              | zero => intro a hh; exact ⟨rfl, by simpa using hh⟩
              | succ k ih =>
                intro a hh; simp only [Nat.succ_add, Mem.allMetaReadable, Bool.and_eq_true] at hh ⊢
                have ⟨p1, p2⟩ := ih (a + 1#64) hh.2
                have e : a + BitVec.ofNat 64 (k + 1) = a + 1#64 + BitVec.ofNat 64 k := by bv_omega
                exact ⟨⟨hh.1, p1⟩, by rw [e]; exact p2⟩
            have h2s : 2 * sz.bytes = sz.bytes + sz.bytes := by omega
            rw [h2s] at h
            exact ⟨⟨(ha1 _ _ _ h.1).1, (hm1 _ _ _ h.2).1⟩, ⟨(ha1 _ _ _ h.1).2, (hm1 _ _ _ h.2).2⟩⟩
          have hrda := (memLocalAgree_readSized hmem (signed := false) hsplit_cr.1).2
          have hrdb := (memLocalAgree_readSized hmem (signed := false) hsplit_cr.2).2
          have hrs1 : ∀ w, (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg w rs =
              (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg w rs := fun w => by cases w <;> cases rs <;> rfl
          have hrs2 : ∀ w, (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg w rs2 =
              (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg w rs2 := fun w => by cases w <;> cases rs2 <;> rfl
          have hrt1 : (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg64 rt =
              (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt := by cases rt <;> rfl
          have hrt2 : (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg64 rt2 =
              (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt2 := by cases rt2 <;> rfl
          simp only [hal, h1.1, h1.2, hcr2, hcw2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            hrda, hrdb, hrs1, hrs2, hrt1, hrt2]
          exact execCasp_branch hmem hrw
  | atomicRmw op sz _acq _rel rs rn rt =>
    dsimp only [execInstPure] at hrun1' ⊢
    have hlse : (!cpu1.lse) = false := by
      cases h : cpu1.lse
      · simp [h, CpuState.setStatus] at hrun1'
      · rfl
    simp only [hlse, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
    by_cases hsp : (!checkRegSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ rn) = true
    · simp [hsp, CpuState.setStatus] at hrun1'
    · have hsp2 : (!checkRegSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ rn) = false := by
        simpa [checkRegSPAligned, CpuState.spAligned] using hsp
      simp only [hsp, hsp2, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
      have hea_eq : (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg64 rn =
          (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rn := by cases rn <;> rfl
      rw [hea_eq]
      generalize hea : (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rn = ea at hrun1' ⊢
      simp only [untagDataAddr_false] at hrun1' ⊢
      by_cases hal : (!sz.isAligned ea) = true
      · simp [hal, CpuState.setStatus] at hrun1'
      · simp only [hal, Bool.false_eq_true, ↓reduceIte] at hrun1'
        by_cases hcrw : (!(m1.canRead ea sz.bytes && m1.canWrite ea sz.bytes)) = true
        · simp [hcrw, CpuState.setStatus] at hrun1'
        · have h1 : m1.canRead ea sz.bytes = true ∧ m1.canWrite ea sz.bytes = true := by
            cases a : m1.canRead ea sz.bytes <;> cases b : m1.canWrite ea sz.bytes <;> simp_all
          have hu := untagDataAddr_eq_of_canRead_other
            ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
            hva1 (by cases sz <;> decide) (by cases sz <;> decide) h1.1
          rw [hu]
          obtain ⟨hcr2, hrd⟩ := memLocalAgree_readSized hmem (signed := false) h1.1
          obtain ⟨hcw2, hrw⟩ := memLocalAgree_canWrite hmem h1.2
          have hrs_eq : (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg64 rs =
              (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rs := by cases rs <;> rfl
          simp only [hal, h1.1, h1.2, hcr2, hcw2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrd, hrs_eq]
          obtain ⟨hm', hfr', hp'⟩ := memLocalAgree_writeSized hmem hrw
            (evalAtomicOp op sz (m1.readSized sz false ea)
              ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rs))
          exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hm', hfr', hp', rfl, rfl, rfl, rfl, rfl⟩
  | ldapr sz rn rt =>
    dsimp only [execInstPure] at hrun1' ⊢
    have hlrcpc : (!cpu1.lrcpc) = false := by
      cases h : cpu1.lrcpc
      · simp [h, CpuState.setStatus] at hrun1'
      · rfl
    simp only [hlrcpc, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
    by_cases hsp : (!checkRegSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ rn) = true
    · simp [hsp, CpuState.setStatus] at hrun1'
    · have hsp2 : (!checkRegSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ rn) = false := by
        simpa [checkRegSPAligned, CpuState.spAligned] using hsp
      simp only [hsp, hsp2, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
      have hea_eq : (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg64 rn =
          (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rn := by cases rn <;> rfl
      rw [hea_eq]
      generalize hea : (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rn = ea at hrun1' ⊢
      simp only [untagDataAddr_false] at hrun1' ⊢
      by_cases hal : (!sz.isAligned ea) = true
      · simp [hal, CpuState.setStatus] at hrun1'
      · simp only [hal, Bool.false_eq_true, ↓reduceIte] at hrun1'
        by_cases hcr : (!m1.canRead ea sz.bytes) = true
        · simp [hcr, CpuState.setStatus] at hrun1'
        · have hcr1 : m1.canRead ea sz.bytes = true := by cases h : m1.canRead ea sz.bytes <;> simp_all
          have hu := untagDataAddr_eq_of_canRead_other
            ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
            hva1 (by cases sz <;> decide) (by cases sz <;> decide) hcr1
          rw [hu]
          obtain ⟨hcr2, hrd⟩ := memLocalAgree_readSized hmem (signed := false) hcr1
          simp only [hal, hcr1, hcr2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrd]
          exact simStep_pure_noMem hmem ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
  | ldapurStlur sz opc rn rt offset =>
    dsimp only [execInstPure] at hrun1' ⊢
    have hlrcpc2 : (!cpu1.lrcpc2Enabled) = false := by
      cases h : cpu1.lrcpc2Enabled
      · simp [h, CpuState.setStatus] at hrun1'
      · rfl
    simp only [hlrcpc2, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
    by_cases hsp : (!checkRegSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ rn) = true
    · simp [hsp, CpuState.setStatus] at hrun1'
    · have hsp2 : (!checkRegSPAligned ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ rn) = false := by
        simpa [checkRegSPAligned, CpuState.spAligned] using hsp
      simp only [hsp, hsp2, Bool.false_eq_true, ↓reduceIte] at hrun1' ⊢
      have hea_eq : (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg64 rn =
          (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rn := by cases rn <;> rfl
      rw [hea_eq]
      generalize hea : (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rn + offset = ea at hrun1' ⊢
      simp only [untagDataAddr_false] at hrun1' ⊢
      by_cases hal : (!sz.isAligned ea) = true
      · simp [hal, CpuState.setStatus] at hrun1'
      · simp only [hal, Bool.false_eq_true, ↓reduceIte] at hrun1'
        by_cases hopc : (opc == 0#2) = true
        · simp only [hopc, ↓reduceIte] at hrun1'
          by_cases hcw : (!m1.canWrite ea sz.bytes) = true
          · simp [hcw, CpuState.setStatus] at hrun1'
          · have hcw1 : m1.canWrite ea sz.bytes = true := by cases h : m1.canWrite ea sz.bytes <;> simp_all
            have hu := untagDataAddr_eq_of_canWrite_other
              ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
              hva1 (by cases sz <;> decide) (by cases sz <;> decide) hcw1
            rw [hu]
            obtain ⟨hcw2, hrw⟩ := memLocalAgree_canWrite hmem hcw1
            have hvt : (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg64 rt =
                (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt := by cases rt <;> rfl
            obtain ⟨hm', hfr', hp'⟩ := memLocalAgree_writeSized hmem hrw
              ((⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt)
            simp only [hal, hopc, hcw1, hcw2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hvt]
            exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hm', hfr', hp', rfl, rfl, rfl, rfl, rfl⟩
        · simp only [hopc, Bool.false_eq_true, ↓reduceIte] at hrun1'
          by_cases hcr : (!m1.canRead ea sz.bytes) = true
          · simp [hcr, CpuState.setStatus] at hrun1'
          · have hcr1 : m1.canRead ea sz.bytes = true := by cases h : m1.canRead ea sz.bytes <;> simp_all
            have hu := untagDataAddr_eq_of_canRead_other
              ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
              hva1 (by cases sz <;> decide) (by cases sz <;> decide) hcr1
            rw [hu]
            obtain ⟨hcr2, hrdf⟩ := memLocalAgree_readSized hmem (signed := false) hcr1
            obtain ⟨_, hrdt⟩ := memLocalAgree_readSized hmem (signed := true) hcr1
            simp only [hal, hopc, hcr1, hcr2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrdf, hrdt]
            by_cases h1 : (opc == 1#2) = true
            · simp only [h1, ↓reduceIte]
              exact simStep_pure_noMem hmem ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
            · by_cases h2 : (opc == 2#2) = true
              · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
                exact simStep_pure_noMem hmem ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
              · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
                exact simStep_pure_noMem hmem ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
  -- SIMD loads & stores + DC ZVA
  | ldrSimd _ _ _ => exact execInstPure_simdMem_agree rfl hva1 hmem hrun1'
  | ldrSimdLit _ _ _ => exact execInstPure_simdMem_agree rfl hva1 hmem hrun1'
  | strSimd _ _ _ => exact execInstPure_simdMem_agree rfl hva1 hmem hrun1'
  | ldpSimd _ _ _ _ => exact execInstPure_simdMem_agree rfl hva1 hmem hrun1'
  | stpSimd _ _ _ _ => exact execInstPure_simdMem_agree rfl hva1 hmem hrun1'
  | ldnpSimd _ _ _ _ _ => exact execInstPure_simdMem_agree rfl hva1 hmem hrun1'
  | stnpSimd _ _ _ _ _ => exact execInstPure_simdMem_agree rfl hva1 hmem hrun1'
  | dcZva _ => exact execInstPure_simdMem_agree rfl hva1 hmem hrun1'
  | dcCvau rt =>
    dsimp only [execInstPure, CpuState.cacheLine] at hrun1' ⊢
    have hea_eq : (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg64 rt =
        (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt := by cases rt <;> rfl
    rw [hea_eq]
    generalize hraw : (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt = rawEa at hrun1' ⊢
    simp only [untagDataAddr_false] at hrun1' ⊢
    by_cases hcr : (!m1.canRead (rawEa &&& cpu1.cacheLine.alignMask) cpu1.cacheLine.bytes) = true
    · simp only [hcr, ↓reduceIte, CpuState.setStatus] at hrun1'; cases hrun1'
    · have hcr1 : m1.canRead (rawEa &&& cpu1.cacheLine.alignMask) cpu1.cacheLine.bytes = true := by
        cases h : m1.canRead (rawEa &&& cpu1.cacheLine.alignMask) cpu1.cacheLine.bytes <;> simp_all
      have hu := untagDataAddr_eq_of_aligned_canRead
        ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
        hva1 hcr1
      rw [hu]
      obtain ⟨hcr2, _⟩ := memLocalAgree_canRead hmem hcr1
      simp only [hcr1, hcr2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact simStep_pure_noMem hmem ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
  | icIvau rt =>
    dsimp only [execInstPure, CpuState.cacheLine] at hrun1' ⊢
    have hea_eq : (⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩ : Arm64.State).readReg64 rt =
        (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt := by cases rt <;> rfl
    rw [hea_eq]
    generalize hraw : (⟨regs1, vregs1, sp1, pc1, ps1, m1, tp1, fpsr1, fpcr1, false, dit1, ef1, em1, cpu1, sve1, ic1, st1, os1⟩ : Arm64.State).readReg64 rt = rawEa at hrun1' ⊢
    simp only [untagDataAddr_false] at hrun1' ⊢
    by_cases hcr : (!m1.canRead (rawEa &&& cpu1.cacheLine.alignMask) cpu1.cacheLine.bytes) = true
    · simp only [hcr, ↓reduceIte, CpuState.setStatus] at hrun1'; cases hrun1'
    · have hcr1 : m1.canRead (rawEa &&& cpu1.cacheLine.alignMask) cpu1.cacheLine.bytes = true := by
        cases h : m1.canRead (rawEa &&& cpu1.cacheLine.alignMask) cpu1.cacheLine.bytes <;> simp_all
      have hu := untagDataAddr_eq_of_aligned_canRead
        ⟨regs1, vregs1, sp1, pc1, ps1, m2, tp1, fpsr1, fpcr1, tbi2, dit2, ef2, em2, cpu1, sve2, ic2, st1, os2⟩
        hva1 hcr1
      rw [hu]
      obtain ⟨hcr2, _⟩ := memLocalAgree_canRead hmem hcr1
      simp only [hcr1, hcr2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact simStep_pure_noMem hmem ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl rfl
  | _ => first | exact False.elim (hnm rfl) | simp [isPureSeqInstr] at hpure

/-! ## 3. Register-31 Irrelevance, Unconditional Exclusive-Monitor Stepping, & `StepReaches` Lift -/

private def setReg31 (v : BitVec 64) (s : Arm64.State) : Arm64.State :=
  { s with regs := s.regs.write 31#5 v }

private theorem machineRegs_ofState_setReg31 (v : BitVec 64) (s : Arm64.State) :
    MachineRegs.ofState (setReg31 v s) = MachineRegs.ofState s := by
  simp [MachineRegs.ofState, setReg31, RegFile.read, RegFile.write]

private theorem sameCpu_setReg31_of_machineRegs {s1 s2 : Arm64.State}
    (hregs : MachineRegs.ofState s2 = MachineRegs.ofState s1)
    (hpc : s2.pc = s1.pc) (htp : s2.tpidrEl0 = s1.tpidrEl0)
    (hfpcr : s2.fpcr = s1.fpcr)
    (hcpu : s2.cpu = s1.cpu)
    (hst : s2.status = s1.status) :
    SameCpu (setReg31 (s2.regs.regs 31#5) s1) s2 := by
  refine ⟨?_, ?_, ?_, hpc.symm, ?_, htp.symm, ?_, hfpcr.symm, hcpu.symm, hst.symm⟩
  · apply RegFile.ext; funext i
    change (if i = 31#5 then s2.regs.regs 31#5 else s1.regs.regs i) = s2.regs.regs i
    by_cases h31 : i = 31#5
    · simp [h31]
    · simp only [h31, ↓reduceIte]
      have hg := congrArg (fun rb => rb.readGpr i) hregs
      simp only [AtomSep.MachineRegs.readGpr_ofState, beq_iff_eq, h31, ↓reduceIte, RegFile.read] at hg
      exact hg.symm
  · dsimp only [setReg31]
    have hv := congrArg (fun rb => rb.simd) hregs
    change AtomSep.SimdRegs.ofVRegFile s2.vregs = AtomSep.SimdRegs.ofVRegFile s1.vregs at hv
    rw [← AtomSep.SimdRegs.toVRegFile_ofVRegFile s1.vregs,
        ← AtomSep.SimdRegs.toVRegFile_ofVRegFile s2.vregs, hv]
  · exact (congrArg (fun rb => rb.sp) hregs).symm
  · exact (congrArg (fun rb => rb.pstate) hregs).symm
  · exact (congrArg (fun rb => rb.fpsr) hregs).symm

private theorem readReg64_setReg31 (v : BitVec 64) (s : Arm64.State) (r : Reg) :
    (setReg31 v s).readReg64 r = s.readReg64 r := by
  cases r with
  | sp => rfl
  | xzr => rfl
  | gpr idx =>
    simp only [CpuState.readReg64, setReg31, RegFile.read, RegFile.write]
    by_cases h : idx = 31#5
    · subst h; rfl
    · simp [beq_eq_false_iff_ne.mpr h, h]

private theorem writeReg64_setReg31 (v : BitVec 64) (s : Arm64.State) (r : Reg) (val : BitVec 64) :
    (setReg31 v s).writeReg64 r val = setReg31 v (s.writeReg64 r val) := by
  cases r with
  | sp => rfl
  | xzr => rfl
  | gpr idx =>
    by_cases h : idx = 31#5
    · subst h; simp [CpuState.writeReg64, setReg31]
    · simp only [CpuState.writeReg64, setReg31, beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]
      congr 1; ext i
      simp only [RegFile.write]
      by_cases hi : i = idx
      · subst hi; simp [h]
      · simp [hi]

private theorem readReg32_setReg31 (v : BitVec 64) (s : Arm64.State) (r : Reg) :
    (setReg31 v s).readReg32 r = s.readReg32 r := by
  simp [CpuState.readReg32, readReg64_setReg31]

private theorem writeReg32_setReg31 (v : BitVec 64) (s : Arm64.State) (r : Reg) (val : BitVec 32) :
    (setReg31 v s).writeReg32 r val = setReg31 v (s.writeReg32 r val) := by
  simp [CpuState.writeReg32, writeReg64_setReg31]

private theorem readReg_setReg31 (v : BitVec 64) (s : Arm64.State) (w : Width) (r : Reg) :
    (setReg31 v s).readReg w r = s.readReg w r := by
  cases w <;> simp [CpuState.readReg, readReg32_setReg31, readReg64_setReg31]

private theorem writeReg_setReg31 (v : BitVec 64) (s : Arm64.State) (w : Width) (r : Reg) (val : BitVec 64) :
    (setReg31 v s).writeReg w r val = setReg31 v (s.writeReg w r val) := by
  simp [CpuState.writeReg, writeReg64_setReg31]

private theorem checkRegSPAligned_setReg31 (v : BitVec 64) (s : Arm64.State) (r : Reg) :
    checkRegSPAligned (setReg31 v s) r = checkRegSPAligned s r := by
  cases r <;> rfl

private theorem checkAddrSPAligned_setReg31 (v : BitVec 64) (s : Arm64.State) (a : AddrMode) :
    checkAddrSPAligned (setReg31 v s) a = checkAddrSPAligned s a := by
  cases a <;> simp [checkAddrSPAligned, checkRegSPAligned_setReg31]

private theorem evalAddrMode_setReg31 (v : BitVec 64) (s : Arm64.State) (a : AddrMode) :
    evalAddrMode (setReg31 v s) a = evalAddrMode s a := by
  cases a <;> simp [evalAddrMode, readReg64_setReg31]

private theorem setReg31_mem (v : BitVec 64) (s : Arm64.State) : (setReg31 v s).mem = s.mem := rfl
private theorem setReg31_pc (v : BitVec 64) (s : Arm64.State) : (setReg31 v s).pc = s.pc := rfl
private theorem setReg31_sp (v : BitVec 64) (s : Arm64.State) : (setReg31 v s).sp = s.sp := rfl
private theorem setReg31_vregs (v : BitVec 64) (s : Arm64.State) : (setReg31 v s).vregs = s.vregs := rfl
private theorem setReg31_pstate (v : BitVec 64) (s : Arm64.State) : (setReg31 v s).pstate = s.pstate := rfl
private theorem setReg31_tpidr (v : BitVec 64) (s : Arm64.State) : (setReg31 v s).tpidrEl0 = s.tpidrEl0 := rfl
private theorem setReg31_fpsr (v : BitVec 64) (s : Arm64.State) : (setReg31 v s).fpsr = s.fpsr := rfl
private theorem setReg31_fpcr (v : BitVec 64) (s : Arm64.State) : (setReg31 v s).fpcr = s.fpcr := rfl
private theorem setReg31_tbi0 (v : BitVec 64) (s : Arm64.State) : (setReg31 v s).tbi0 = s.tbi0 := rfl
private theorem untagDataAddr_setReg31 (v : BitVec 64) (s : Arm64.State) (a : BitVec 64) :
    (setReg31 v s).untagDataAddr a = s.untagDataAddr a := rfl

private theorem advancePC_setReg31 (v : BitVec 64) (s : Arm64.State) :
    (setReg31 v s).advancePC = setReg31 v s.advancePC := rfl

private theorem setPC_setReg31 (v : BitVec 64) (s : Arm64.State) (pc' : BitVec 64) :
    (setReg31 v s).setPC pc' = setReg31 v (s.setPC pc') := rfl

private theorem setPState_setReg31 (v : BitVec 64) (s : Arm64.State) (ps : PState) :
    (setReg31 v s).setPState ps = setReg31 v (s.setPState ps) := rfl

private theorem setStatus_setReg31 (v : BitVec 64) (s : Arm64.State) (st : ExecStatus) :
    (setReg31 v s).setStatus st = setReg31 v (s.setStatus st) := rfl

private theorem orFpsr_setReg31 (v : BitVec 64) (s : Arm64.State) (f : BitVec 32) :
    (setReg31 v s).orFpsr f = setReg31 v (s.orFpsr f) := rfl

private theorem setMem_setReg31 (v : BitVec 64) (s : Arm64.State) (m : Memory) :
    (setReg31 v s).setMem m = setReg31 v (s.setMem m) := rfl

private theorem storeMem_setReg31 (v : BitVec 64) (s : Arm64.State) (m : Memory) :
    (setReg31 v s).storeMem m = setReg31 v (s.storeMem m) := rfl

private theorem clearExclMon_setReg31 (v : BitVec 64) (s : Arm64.State) :
    (setReg31 v s).clearExclMon = setReg31 v s.clearExclMon := rfl

private theorem setReg31_cpu (v : BitVec 64) (s : Arm64.State) :
    (setReg31 v s).cpu = s.cpu := rfl

private theorem setReg31_zvaGranule (v : BitVec 64) (s : Arm64.State) :
    (setReg31 v s).zvaGranule = s.zvaGranule := rfl

private theorem setReg31_cacheLine (v : BitVec 64) (s : Arm64.State) :
    (setReg31 v s).cacheLine = s.cacheLine := rfl

private theorem writeVReg128_setReg31 (v : BitVec 64) (s : Arm64.State) (i : BitVec 5) (x : BitVec 128) :
    (setReg31 v s).writeVReg128 i x = setReg31 v (s.writeVReg128 i x) := rfl

private theorem writeVReg64_setReg31 (v : BitVec 64) (s : Arm64.State) (i : BitVec 5) (x : BitVec 64) :
    (setReg31 v s).writeVReg64 i x = setReg31 v (s.writeVReg64 i x) := rfl

private theorem writeVReg32_setReg31 (v : BitVec 64) (s : Arm64.State) (i : BitVec 5) (x : BitVec 32) :
    (setReg31 v s).writeVReg32 i x = setReg31 v (s.writeVReg32 i x) := rfl

private theorem writeVReg16_setReg31 (v : BitVec 64) (s : Arm64.State) (i : BitVec 5) (x : BitVec 16) :
    (setReg31 v s).writeVReg16 i x = setReg31 v (s.writeVReg16 i x) := rfl

private theorem applySimdResult_setReg31 (v : BitVec 64) (s : Arm64.State)
    (d : BitVec 5) (res : Except String (BitVec 128)) :
    applySimdResult (setReg31 v s) d res = setReg31 v (applySimdResult s d res) := by
  unfold applySimdResult; cases res <;> rfl

private theorem applySimdSatResult_setReg31 (v : BitVec 64) (s : Arm64.State)
    (d : BitVec 5) (res : Except String (BitVec 128)) (satFlags : Option (BitVec 32)) :
    applySimdSatResult (setReg31 v s) d res satFlags = setReg31 v (applySimdSatResult s d res satFlags) := by
  unfold applySimdSatResult; cases res <;> cases satFlags <;> rfl

private theorem execCondCompare_setReg31 (v : BitVec 64) (s : Arm64.State)
    (w : Width) (isSub isImm : Bool) (rn : Reg) (rhs : BitVec 64) (rm : Reg)
    (nzcv : BitVec 4) (cond : CondCode) :
    execCondCompare w isSub isImm rn rhs rm nzcv cond (setReg31 v s) =
      setReg31 v (execCondCompare w isSub isImm rn rhs rm nzcv cond s) := by
  unfold execCondCompare
  rw [readReg_setReg31, readReg_setReg31]
  have hcond : ConditionHolds cond (setReg31 v s).pstate = ConditionHolds cond s.pstate := rfl
  rw [hcond]
  cases ConditionHolds cond s.pstate with
  | false => rfl
  | true =>
    dsimp only [↓reduceIte]
    cases (evalAddSub w (if isSub = true then AddSubOp.SUBS else AddSubOp.ADDS)
      (s.readReg w rn) (if isImm = true then rhs else s.readReg w rm)).2 <;> rfl

private theorem applyWb_setReg31 (v : BitVec 64) (s : Arm64.State) (wb : Option (Reg × BitVec 64)) :
    (match wb with | some (b, nb) => (setReg31 v s).writeReg64 b nb | none => setReg31 v s) =
      setReg31 v (match wb with | some (b, nb) => s.writeReg64 b nb | none => s) := by
  cases wb with
  | none => rfl
  | some p => exact writeReg64_setReg31 v s p.1 p.2

private theorem setReg31_ite {c : Prop} {d : Decidable c} {v : BitVec 64} {a1 b1 a2 b2 : Arm64.State}
    (ht : a1 = setReg31 v a2) (hf : b1 = setReg31 v b2) :
    @ite _ c d a1 b1 = setReg31 v (@ite _ c d a2 b2) := by
  by_cases h : c <;> simp [h, ht, hf]

private theorem setReg31_option {α : Type} {o : Option α} {v : BitVec 64}
    {f1 f2 : α → Arm64.State} {d1 d2 : Arm64.State}
    (hs : ∀ a, f1 a = setReg31 v (f2 a)) (hn : d1 = setReg31 v d2) :
    (match o with | some a => f1 a | none => d1) =
      setReg31 v (match o with | some a => f2 a | none => d2) := by
  cases o with | none => exact hn | some a => exact hs a

private theorem setReg31_except {ε α : Type} {e : Except ε α} {v : BitVec 64}
    {f1 f2 : α → Arm64.State} {g1 g2 : ε → Arm64.State}
    (hok : ∀ a, f1 a = setReg31 v (f2 a)) (herr : ∀ er, g1 er = setReg31 v (g2 er)) :
    (match e with | .ok a => f1 a | .error er => g1 er) =
      setReg31 v (match e with | .ok a => f2 a | .error er => g2 er) := by
  cases e with | ok a => exact hok a | error er => exact herr er

private theorem setReg31_congr_advancePC {v : BitVec 64} {s1 s2 : Arm64.State}
    (h : s1 = setReg31 v s2) : s1.advancePC = setReg31 v s2.advancePC := by rw [h]; rfl
private theorem setReg31_congr_setPC {v : BitVec 64} {s1 s2 : Arm64.State} {p : BitVec 64}
    (h : s1 = setReg31 v s2) : s1.setPC p = setReg31 v (s2.setPC p) := by rw [h]; rfl
private theorem setReg31_congr_setPState {v : BitVec 64} {s1 s2 : Arm64.State} {ps : PState}
    (h : s1 = setReg31 v s2) : s1.setPState ps = setReg31 v (s2.setPState ps) := by rw [h]; rfl
private theorem setReg31_congr_setStatus {v : BitVec 64} {s1 s2 : Arm64.State} {st : ExecStatus}
    (h : s1 = setReg31 v s2) : s1.setStatus st = setReg31 v (s2.setStatus st) := by rw [h]; rfl
private theorem setReg31_congr_orFpsr {v : BitVec 64} {s1 s2 : Arm64.State} {f : BitVec 32}
    (h : s1 = setReg31 v s2) : s1.orFpsr f = setReg31 v (s2.orFpsr f) := by rw [h]; rfl
private theorem setReg31_congr_dsbIcache {v : BitVec 64} {s1 s2 : Arm64.State}
    (h : s1 = setReg31 v s2) : s1.dsbIcache = setReg31 v s2.dsbIcache := by rw [h]; rfl
private theorem setReg31_congr_isbIcache {v : BitVec 64} {s1 s2 : Arm64.State}
    (h : s1 = setReg31 v s2) : s1.isbIcache = setReg31 v s2.isbIcache := by rw [h]; rfl
private theorem setReg31_congr_writeReg {v : BitVec 64} {s1 s2 : Arm64.State} {w : Width} {r : Reg} {x : BitVec 64}
    (h : s1 = setReg31 v s2) : s1.writeReg w r x = setReg31 v (s2.writeReg w r x) := by rw [h]; exact writeReg_setReg31 v s2 w r x
private theorem setReg31_congr_writeReg64 {v : BitVec 64} {s1 s2 : Arm64.State} {r : Reg} {x : BitVec 64}
    (h : s1 = setReg31 v s2) : s1.writeReg64 r x = setReg31 v (s2.writeReg64 r x) := by rw [h]; exact writeReg64_setReg31 v s2 r x
private theorem setReg31_congr_writeReg32 {v : BitVec 64} {s1 s2 : Arm64.State} {r : Reg} {x : BitVec 32}
    (h : s1 = setReg31 v s2) : s1.writeReg32 r x = setReg31 v (s2.writeReg32 r x) := by rw [h]; exact writeReg32_setReg31 v s2 r x
private theorem setReg31_congr_writeVReg128 {v : BitVec 64} {s1 s2 : Arm64.State} {i : BitVec 5} {x : BitVec 128}
    (h : s1 = setReg31 v s2) : s1.writeVReg128 i x = setReg31 v (s2.writeVReg128 i x) := by rw [h]; rfl
private theorem setReg31_congr_writeVReg64 {v : BitVec 64} {s1 s2 : Arm64.State} {i : BitVec 5} {x : BitVec 64}
    (h : s1 = setReg31 v s2) : s1.writeVReg64 i x = setReg31 v (s2.writeVReg64 i x) := by rw [h]; rfl
private theorem setReg31_congr_writeVReg32 {v : BitVec 64} {s1 s2 : Arm64.State} {i : BitVec 5} {x : BitVec 32}
    (h : s1 = setReg31 v s2) : s1.writeVReg32 i x = setReg31 v (s2.writeVReg32 i x) := by rw [h]; rfl
private theorem setReg31_congr_writeVReg16 {v : BitVec 64} {s1 s2 : Arm64.State} {i : BitVec 5} {x : BitVec 16}
    (h : s1 = setReg31 v s2) : s1.writeVReg16 i x = setReg31 v (s2.writeVReg16 i x) := by rw [h]; rfl
private theorem setReg31_congr_applySimdResult {v : BitVec 64} {s1 s2 : Arm64.State} {d : BitVec 5} {res : Except String (BitVec 128)}
    (h : s1 = setReg31 v s2) : applySimdResult s1 d res = setReg31 v (applySimdResult s2 d res) := by rw [h]; exact applySimdResult_setReg31 v s2 d res
private theorem setReg31_congr_applySimdSatResult {v : BitVec 64} {s1 s2 : Arm64.State} {d : BitVec 5} {res : Except String (BitVec 128)} {sf : Option (BitVec 32)}
    (h : s1 = setReg31 v s2) : applySimdSatResult s1 d res sf = setReg31 v (applySimdSatResult s2 d res sf) := by rw [h]; exact applySimdSatResult_setReg31 v s2 d res sf

private def isPureNoMemGpr : Instr → Bool
  | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield .. | .extr ..
  | .b .. | .bl .. | .bCond .. | .cbz .. | .tbz .. | .br .. | .blr .. | .ret ..
  | .nop | .hint .. | .barrier ..
  | .logicalShift .. | .addSubShift .. | .addSubExt .. | .addSubCarry ..
  | .condCompareReg .. | .condCompareImm .. | .condSelect ..
  | .dataProc1 .. | .dataProc2 .. | .dataProc3 .. | .crc32 ..
  | .prfm .. | .prfmLit .. => true
  | _ => false

private theorem execInstPure_setReg31_pureNoMemGpr (inst : Instr) (v : BitVec 64) (s : Arm64.State)
    (hnm : isPureNoMemGpr inst = true) :
    execInstPure inst (setReg31 v s) = setReg31 v (execInstPure inst s) := by
  cases inst
  all_goals first
    | (simp [isPureNoMemGpr] at hnm; done)
    | (dsimp only [execInstPure, execAddSubImm, execAddSubExt, execAddSubShift, execAddSubCarry,
        execLogicalImm, execLogicalShift, execMoveWide, execBitfield, execCondSelect,
        execCondCompare, execDataProc1, execDataProc2, execDataProc3]
       repeat first
         | rfl
         | rw [readReg64_setReg31]
         | rw [readReg32_setReg31]
         | rw [readReg_setReg31]
         | rw [setReg31_pc]
         | rw [setReg31_pstate]
         | rw [setReg31_cpu]
         | refine setReg31_ite ?_ ?_
         | refine setReg31_option (fun _ => ?_) ?_
         | refine setReg31_congr_advancePC ?_
         | refine setReg31_congr_dsbIcache ?_
         | refine setReg31_congr_isbIcache ?_
         | refine setReg31_congr_setPC ?_
         | refine setReg31_congr_setPState ?_
         | refine setReg31_congr_setStatus ?_
         | refine setReg31_congr_writeReg ?_
         | refine setReg31_congr_writeReg64 ?_
         | refine setReg31_congr_writeReg32 ?_
         | split)

private def isPureNoMemFp : Instr → Bool
  | .fmovGprVec .. | .fpDataProc1 .. | .fpDataProc2 .. | .fpCompare .. | .fpImm ..
  | .fpCondCompare .. | .fpCondSelect .. | .fpDataProc3 .. | .fpFixedConv .. => true
  | _ => false

private theorem execInstPure_setReg31_pureNoMemFp (inst : Instr) (v : BitVec 64) (s : Arm64.State)
    (hfp : isPureNoMemFp inst = true) :
    execInstPure inst (setReg31 v s) = setReg31 v (execInstPure inst s) := by
  cases inst
  all_goals first
    | (simp [isPureNoMemFp] at hfp; done)
    | (dsimp only [execInstPure, CpuState.readVReg128, CpuState.readVReg64,
        CpuState.readVReg32, CpuState.readVReg16]
       repeat first
         | rfl
         | rw [readReg64_setReg31]
         | rw [readReg32_setReg31]
         | rw [setReg31_vregs]
         | rw [setReg31_pstate]
         | rw [setReg31_fpsr]
         | rw [setReg31_cpu]
         | refine setReg31_ite ?_ ?_
         | refine setReg31_option (fun _ => ?_) ?_
         | refine setReg31_except (fun _ => ?_) (fun _ => ?_)
         | refine setReg31_congr_advancePC ?_
         | refine setReg31_congr_setPState ?_
         | refine setReg31_congr_setStatus ?_
         | refine setReg31_congr_orFpsr ?_
         | refine setReg31_congr_writeReg ?_
         | refine setReg31_congr_writeReg64 ?_
         | refine setReg31_congr_writeReg32 ?_
         | refine setReg31_congr_writeVReg128 ?_
         | refine setReg31_congr_writeVReg64 ?_
         | refine setReg31_congr_writeVReg32 ?_
         | refine setReg31_congr_writeVReg16 ?_
         | split)

private theorem execInstPure_setReg31_pureNoMemSimd (inst : Instr) (v : BitVec 64) (s : Arm64.State)
    (hnm : isPureNoMemInstr inst = true) (hng : isPureNoMemGpr inst = false) (hnf : isPureNoMemFp inst = false) :
    execInstPure inst (setReg31 v s) = setReg31 v (execInstPure inst s) := by
  cases inst
  all_goals first
    | (simp [isPureNoMemInstr] at hnm; done)
    | (simp [isPureNoMemGpr] at hng; done)
    | (simp [isPureNoMemFp] at hnf; done)
    | (dsimp only [execInstPure, CpuState.readVReg128, CpuState.readVReg64,
        CpuState.readVReg32, CpuState.readVReg16]
       repeat first
         | rfl
         | rw [readReg64_setReg31]
         | rw [readReg32_setReg31]
         | rw [setReg31_vregs]
         | rw [setReg31_fpsr]
         | rw [setReg31_cpu]
         | refine setReg31_ite ?_ ?_
         | refine setReg31_option (fun _ => ?_) ?_
         | refine setReg31_except (fun _ => ?_) (fun _ => ?_)
         | refine setReg31_congr_advancePC ?_
         | refine setReg31_congr_setStatus ?_
         | refine setReg31_congr_orFpsr ?_
         | refine setReg31_congr_writeReg ?_
         | refine setReg31_congr_writeReg64 ?_
         | refine setReg31_congr_writeReg32 ?_
         | refine setReg31_congr_writeVReg128 ?_
         | refine setReg31_congr_writeVReg64 ?_
         | refine setReg31_congr_writeVReg32 ?_
         | refine setReg31_congr_writeVReg16 ?_
         | refine setReg31_congr_applySimdResult ?_
         | refine setReg31_congr_applySimdSatResult ?_
         | split)

private theorem execInstPure_setReg31_pureNoMem (inst : Instr) (v : BitVec 64) (s : Arm64.State)
    (hnm : isPureNoMemInstr inst = true) :
    execInstPure inst (setReg31 v s) = setReg31 v (execInstPure inst s) := by
  cases hg : isPureNoMemGpr inst with
  | true => exact execInstPure_setReg31_pureNoMemGpr inst v s hg
  | false =>
    cases hf : isPureNoMemFp inst with
    | true => exact execInstPure_setReg31_pureNoMemFp inst v s hf
    | false => exact execInstPure_setReg31_pureNoMemSimd inst v s hnm hg hf

private theorem setReg31_dit (v : BitVec 64) (s : Arm64.State) : (setReg31 v s).dit = s.dit := rfl
private theorem setFpsr_setReg31 (v : BitVec 64) (s : Arm64.State) (f : BitVec 32) :
    (setReg31 v s).setFpsr f = setReg31 v (s.setFpsr f) := rfl
private theorem setFpcr_setReg31 (v : BitVec 64) (s : Arm64.State) (f : BitVec 32) :
    (setReg31 v s).setFpcr f = setReg31 v (s.setFpcr f) := rfl
private theorem setDit_setReg31 (v : BitVec 64) (s : Arm64.State) (d : Bool) :
    (setReg31 v s).setDit d = setReg31 v (s.setDit d) := rfl
private theorem dcCvauLine_setReg31 (v : BitVec 64) (s : Arm64.State) (ea : BitVec 64) :
    (setReg31 v s).dcCvauLine ea = setReg31 v (s.dcCvauLine ea) := rfl
private theorem icIvauLine_setReg31 (v : BitVec 64) (s : Arm64.State) (ea : BitVec 64) :
    (setReg31 v s).icIvauLine ea = setReg31 v (s.icIvauLine ea) := rfl

private theorem execInstPure_setReg31 (inst : Instr) (v : BitVec 64) (s : Arm64.State)
    (hpure : isPureSeqInstr inst = true) :
    execInstPure inst (setReg31 v s) = setReg31 v (execInstPure inst s) := by
  by_cases hnm : isPureNoMemInstr inst = true
  · exact execInstPure_setReg31_pureNoMem inst v s hnm
  · cases inst with
    | ldr | ldrLit | ldp | ldnp
    | str | stp | stnp
    | ldarStlr
    | cas | casp
    | atomicRmw | ldapr | ldapurStlur
    | ldrSimd | ldrSimdLit | strSimd
    | ldpSimd | stpSimd | ldnpSimd | stnpSimd
    | dcZva | dcCvau | icIvau | udf | sysReg | system =>
      dsimp only [execInstPure, execLdr, execLdrLit, execLdp, execStr, execStp]
      repeat first
        | rfl
        | rw [readReg64_setReg31]
        | rw [readReg32_setReg31]
        | rw [readReg_setReg31]
        | rw [checkRegSPAligned_setReg31]
        | rw [checkAddrSPAligned_setReg31]
        | rw [evalAddrMode_setReg31]
        | rw [untagDataAddr_setReg31]
        | rw [setReg31_mem]
        | rw [setReg31_pc]
        | rw [setReg31_sp]
        | rw [setReg31_vregs]
        | rw [setReg31_pstate]
        | rw [setReg31_tpidr]
        | rw [setReg31_fpsr]
        | rw [setReg31_fpcr]
        | rw [setReg31_tbi0]
        | rw [setReg31_dit]
        | rw [setReg31_cpu]
        | rw [setReg31_zvaGranule]
        | rw [setReg31_cacheLine]
        | refine setReg31_ite ?_ ?_
        | refine setReg31_congr_advancePC ?_
        | refine setReg31_congr_setPC ?_
        | refine setReg31_congr_setPState ?_
        | refine setReg31_congr_setStatus ?_
        | refine setReg31_congr_writeReg ?_
        | refine setReg31_congr_writeReg64 ?_
        | refine setReg31_congr_writeReg32 ?_
        | refine setReg31_congr_writeVReg128 ?_
        | refine setReg31_congr_writeVReg64 ?_
        | refine setReg31_congr_writeVReg32 ?_
        | refine setReg31_congr_writeVReg16 ?_
        | rw [setMem_setReg31]
        | rw [storeMem_setReg31]
        | rw [clearExclMon_setReg31]
        | rw [setFpsr_setReg31]
        | rw [setFpcr_setReg31]
        | rw [setDit_setReg31]
        | rw [dcCvauLine_setReg31]
        | rw [icIvauLine_setReg31]
        | rw [applyWb_setReg31]
        | split
    | _ =>
      first | exact False.elim (hnm rfl) | simp [isPureSeqInstr] at hpure

private theorem optExclRes_op_none_l (x : Option (Iris.Excl (DiscreteVal ExclRes))) :
    x • (none : Option (Iris.Excl (DiscreteVal ExclRes))) = x := by cases x <;> rfl
private theorem optExclRes_none_op_l (x : Option (Iris.Excl (DiscreteVal ExclRes))) :
    (none : Option (Iris.Excl (DiscreteVal ExclRes))) • x = x := by cases x <;> rfl
private theorem optExclRes_some_op_some_l (a b : Iris.Excl (DiscreteVal ExclRes)) :
    (some a : Option (Iris.Excl (DiscreteVal ExclRes))) • some b = some .invalid := rfl

/-- Unconditional Slot-13 exclusive-monitor update for any memory-preserving `applyThreadSingle`
    step (`invOthers = false`, `s'.mem = ms.shared.mem`) with arbitrary `newMon : Option ExclMonitor`:
    always yields `exclMonAt tid none` without requiring `newMon = none ∨ newMon = ts.exclMon`. -/
theorem exclMon_step_apply_ro {Extra : Nat → Iris.GFunctor} {ms : GhostMtState} {tid : Tid}
    {ts : ThreadState} {s' : Arm64.State} {newMon : Option ExclMonitor} {r : ExclRes}
    (hmem : s'.mem = ms.shared.mem) :
    iprop(ownExclMonAuth (Extra := Extra) ms ∗ exclMonAt tid r) ⊢
      iprop(|==> (ownExclMonAuth (ms.applyThreadSingle tid ts s' newMon false) ∗
                  exclMonAt tid none)) :=
  AtomSep.MtIris.exclMon_step_apply_ro hmem

private theorem writeReg64_mem (s : Arm64.State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := rfl
private theorem writeReg32_mem (s : Arm64.State) (r : Reg) (v : BitVec 32) :
    (s.writeReg32 r v).mem = s.mem := rfl
private theorem writeReg_mem (s : Arm64.State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).mem = s.mem := rfl
private theorem writeVReg128_mem (s : Arm64.State) (i : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 i v).mem = s.mem := rfl
private theorem writeVReg64_mem (s : Arm64.State) (i : BitVec 5) (v : BitVec 64) :
    (s.writeVReg64 i v).mem = s.mem := rfl
private theorem writeVReg32_mem (s : Arm64.State) (i : BitVec 5) (v : BitVec 32) :
    (s.writeVReg32 i v).mem = s.mem := rfl
private theorem writeVReg16_mem (s : Arm64.State) (i : BitVec 5) (v : BitVec 16) :
    (s.writeVReg16 i v).mem = s.mem := rfl
private theorem advancePC_mem (s : Arm64.State) : s.advancePC.mem = s.mem := rfl
private theorem setStatus_mem (s : Arm64.State) (st : ExecStatus) : (s.setStatus st).mem = s.mem := rfl
private theorem applyWb_mem (s : Arm64.State) (wb : Option (Reg × BitVec 64)) :
    (match wb with | some (b, nb) => s.writeReg64 b nb | none => s).mem = s.mem := by
  cases wb <;> rfl

private theorem setPState_mem (s : Arm64.State) (ps : PState) : (s.setPState ps).mem = s.mem := rfl
private theorem setFpsr_mem (s : Arm64.State) (f : BitVec 32) : (s.setFpsr f).mem = s.mem := rfl
private theorem setFpcr_mem (s : Arm64.State) (f : BitVec 32) : (s.setFpcr f).mem = s.mem := rfl
private theorem setDit_mem (s : Arm64.State) (d : Bool) : (s.setDit d).mem = s.mem := rfl
private theorem dcCvauLine_mem (s : Arm64.State) (ea : BitVec 64) : (s.dcCvauLine ea).mem = s.mem := rfl
private theorem icIvauLine_mem (s : Arm64.State) (ea : BitVec 64) : (s.icIvauLine ea).mem = s.mem := rfl

private theorem execInstPure_mem_eq_of_not_mayWrite {inst : Instr} {s : Arm64.State}
    (hpure : isPureSeqInstr inst = true) (hnowr : instrMayWriteMem inst = false) :
    (execInstPure inst s).mem = s.mem := by
  by_cases hnm : isPureNoMemInstr inst = true
  · rcases s with ⟨regs, vregs, sp, pc, ps, m, tp, fpsr, fpcr, tbi0, dit, ef, em, cpu, sve, ic, st, os⟩
    exact (execInstPure_pureNoMem_agree hnm (m1 := m) (m2 := m) (fpcr1 := fpcr)
      (tbi1 := tbi0) (tbi2 := tbi0) (dit1 := dit) (dit2 := dit)
      (ef1 := ef) (ef2 := ef) (em1 := em) (em2 := em) (cpu1 := cpu)
      (sve1 := sve) (sve2 := sve) (ic1 := ic) (ic2 := ic)
      (os1 := os) (os2 := os)).2.1
  · cases inst with
    | ldr | ldrLit | ldp | ldnp
    | ldapr
    | ldrSimd | ldrSimdLit | ldpSimd | ldnpSimd
    | dcCvau | icIvau | udf | sysReg | system =>
      dsimp only [execInstPure, execLdr, execLdrLit, execLdp]
      repeat first
        | rfl
        | contradiction
        | rw [advancePC_mem]
        | rw [setStatus_mem]
        | rw [setPState_mem]
        | rw [setFpsr_mem]
        | rw [setFpcr_mem]
        | rw [setDit_mem]
        | rw [dcCvauLine_mem]
        | rw [icIvauLine_mem]
        | rw [writeReg_mem]
        | rw [writeReg64_mem]
        | rw [writeReg32_mem]
        | rw [writeVReg128_mem]
        | rw [writeVReg64_mem]
        | rw [writeVReg32_mem]
        | rw [writeVReg16_mem]
        | rw [applyWb_mem]
        | split
    | ldarStlr _ isLoad _ _ =>
      cases isLoad with
      | false => simp [instrMayWriteMem] at hnowr
      | true =>
        dsimp only [execInstPure]
        simp only [↓reduceIte]
        repeat first
          | rfl
          | contradiction
          | rw [advancePC_mem]
          | rw [setStatus_mem]
          | rw [writeReg_mem]
          | rw [writeReg64_mem]
          | split
    | ldapurStlur _ opc _ _ _ =>
      have hopc : (opc == 0#2) = false := by simpa [instrMayWriteMem] using hnowr
      dsimp only [execInstPure]
      simp only [hopc, Bool.false_eq_true, ↓reduceIte]
      repeat first
        | rfl
        | contradiction
        | rw [advancePC_mem]
        | rw [setStatus_mem]
        | rw [writeReg_mem]
        | rw [writeReg64_mem]
        | split
    | _ =>
      first | exact False.elim (hnm rfl)
            | (simp [isPureSeqInstr] at hpure; done)
            | (simp [instrMayWriteMem] at hnowr; done)

private theorem execThreadPure_apply_spec (ms : MtState) (tid : Tid) (ts : ThreadState)
    {inst : Instr} (hpure : isPureSeqInstr inst = true) :
    ∃ newMon invOthers,
      (newMon = none ∨ newMon = ts.exclMon) ∧
      execThreadPure ms tid ts inst =
        ms.applyThreadSingle tid ts (execInstPure inst (ms.toThreadSingle ts)) newMon invOthers ∧
      (invOthers = false → (execInstPure inst (ms.toThreadSingle ts)).mem = ms.shared.mem) := by
  have hnld : isExclLoadInstrU inst = false := by
    cases inst <;> simp_all [isPureSeqInstr, isExclLoadInstrU]
  have hmon : (execInstPure inst (ms.toThreadSingle ts)).exclMon = none ∨
      (execInstPure inst (ms.toThreadSingle ts)).exclMon = ts.exclMon :=
    execInstPure_exclMon_none_or_eq inst (ms.toThreadSingle ts) hnld
  cases inst with
  | ldxr _ _ _ _ => simp [isPureSeqInstr] at hpure
  | ldxp _ _ _ _ _ => simp [isPureSeqInstr] at hpure
  | stxr _ _ _ _ _ => simp [isPureSeqInstr] at hpure
  | stxp _ _ _ _ _ _ => simp [isPureSeqInstr] at hpure
  | barrier _ _ => exact ⟨_, false, hmon, rfl, fun _ => execInstPure_mem_eq_of_not_mayWrite rfl rfl⟩
  | _ =>
    refine ⟨_, instrMayWriteMem _, hmon, rfl, fun hnowr => ?_⟩
    exact execInstPure_mem_eq_of_not_mayWrite hpure hnowr

/-- Unconditional Slot-13 exclusive-monitor update for ANY `execThreadPure` step of a pure
    sequential instruction (`isPureSeqInstr inst = true`): transitions `exclMonAt tid r` to
    `exclMonAt tid none` with ZERO `hNoStxr` / monitor-preservation side conditions. -/
theorem exclMon_step_execThreadPure {Extra : Nat → Iris.GFunctor} {ms : GhostMtState} {tid : Tid}
    {ts : ThreadState} {inst : Instr} {newMon : Option ExclMonitor} {invOthers : Bool} {r : ExclRes}
    (hpure : isPureSeqInstr inst = true)
    (hnowr : invOthers = false → instrMayWriteMem inst = false) :
    iprop(ownExclMonAuth (Extra := Extra) ms ∗ exclMonAt tid r) ⊢
      iprop(|==> (ownExclMonAuth (ms.applyThreadSingle tid ts (execInstPure inst (ms.toThreadSingle ts)) newMon invOthers) ∗
                  exclMonAt tid none)) :=
  AtomSep.MtIris.exclMon_step_apply fun h => execInstPure_mem_eq_of_not_mayWrite hpure (hnowr h)

/-! ### Exclusive Read-Write Domain Fragment (`rwMemFrag`) & Local Step Update -/

/-- Exclusive non-lazyFree `Perm.rw` data-memory fragment covering exactly `rwDom`. -/
def rwMemLinuxFrag (rwDom : BitVec 64 → Bool) (m : Memory) : AtomSep.LinuxMemFrag where
  dataMem := fun a =>
    if rwDom a then (some (.inr (.own 1, Iris.toAgree ⟨m.read8 a⟩)) : Option AtomSep.DataCellUR) else none
  codeMem := fun _ => none
  os := {}

/-- Machine fragment wrapping `rwMemLinuxFrag rwDom m`. -/
def rwMemFrag (rwDom : BitVec 64 → Bool) (m : Memory) : MachineFrag :=
  AtomSep.ofLinuxCore (rwMemLinuxFrag rwDom m)

private theorem dataCellRel_rw_own1_frame_none {m : Memory} {a : BitVec 64} {b : BitVec 8}
    {c_bf : Option AtomSep.DataCellUR} {c : AtomSep.DataCellUR}
    (hc : (some (.inr (.own 1, Iris.toAgree ⟨b⟩)) : Option AtomSep.DataCellUR) • c_bf = some c)
    (h : AtomSep.DataCellRel m a c) :
    c_bf = none ∧ m.perm a = some Perm.rw ∧ m.isLazyFree a = false ∧ m.read8 a = b := by
  cases c_bf with
  | none =>
    cases hc
    rcases h with ⟨_, b', hag, hnlf, hr8, hperm⟩
    have hb : b = b' := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag)
    exact ⟨rfl, hperm, hnlf, hr8.trans hb.symm⟩
  | some cb =>
    cases cb with
    | inl _ => cases hc; exact False.elim h
    | invalid => cases hc; exact False.elim h
    | inr p =>
      rcases p with ⟨dq, ag⟩
      cases hc
      have hnv : ¬ ✓ (DFrac.own 1 • dq : DFrac) := by
        cases dq with
        | own q =>
          intro hv
          have hle : ((1 : Qp) + q).val ≤ 1 := DFrac.valid_own.mp hv
          have hpos := q.2
          grind
        | discard =>
          intro hv
          have hlt : (1 : Qp).val < 1 := DFrac.valid_own_op_discard.mp hv
          grind
        | ownDiscard q =>
          intro hv
          have hlt : ((1 : Qp) + q).val < 1 := hv
          have hpos := q.2
          grind
      exact False.elim (hnv h.1)

private theorem rwMemFrag_agree {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {rwDom : BitVec 64 → Bool} {m_min : Memory}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (rwMemFrag rwDom m_min))) :
    ∀ a, rwDom a = true →
      ms.shared.mem.perm a = some Perm.rw ∧
      ms.shared.mem.isLazyFree a = false ∧
      ms.shared.mem.read8 a = m_min.read8 a := by
  have hm := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
  rw [projectTid_atTid] at hm
  intro a ha
  have hdc := hm.2.2.1 a (Iris.Csum.inr (.own 1, Iris.toAgree ⟨m_min.read8 a⟩)) (by
    simp [rwMemFrag, rwMemLinuxFrag, AtomSep.ofLinuxCore, ha])
  rcases hdc with ⟨_, b', hag, hnlf, hr8, hperm⟩
  have hb : m_min.read8 a = b' := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag)
  exact ⟨hperm, hnlf, hr8.trans hb.symm⟩

private theorem ownMtStateAuth_update_rwLocal {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {inst : Instr}
    {newMon : Option ExclMonitor} {invOthers : Bool}
    {rwDom roDom : BitVec 64 → Bool} {s_min s_min' : Arm64.State}
    (hts : ms.threads tid = some ts)
    (hpure : isPureSeqInstr inst = true)
    (hmon_eq : newMon = none ∨ newMon = ts.exclMon)
    (hva : UserVaMapped ms.shared.mem)
    (hsig : MtSigStateInv ms)
    (hsim : SimStep rwDom roDom (setReg31 (ts.regs.regs 31#5) s_min) (ms.toThreadSingle ts)
      (setReg31 (ts.regs.regs 31#5) s_min') (execInstPure inst (ms.toThreadSingle ts))) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗
          regsOwnAt tid (MachineRegs.ofState s_min) ∗
          ownMtFrag (atTid tid (rwMemFrag rwDom s_min.mem))) ⊢
      iprop(|==> (ownMtStateAuth (ms.applyThreadSingle tid ts (execInstPure inst (ms.toThreadSingle ts)) newMon invOthers) ∗
                  regsOwnAt tid (MachineRegs.ofState s_min') ∗
                  ownMtFrag (atTid tid (rwMemFrag rwDom s_min'.mem)))) := by
  let s2 := ms.toThreadSingle ts
  let s2' := execInstPure inst s2
  simp only [regsOwnAt_eq]
  rw [← ownMtFrag_op (atTid tid (fragRegs _)), ← ownMtFrag_op (atTid tid (fragRegs _)),
      ← atTid_op, ← atTid_op]
  have hallocVm := AtomSep.Effects.execInstPure_allocVmPub inst s2
  have hperm_vm : ∀ a, s2'.mem.perm a = s2.mem.perm a := fun a =>
    congrFun (congrArg AtomSep.Effects.AllocVmPub.perm hallocVm) a
  have hanon_vm : ∀ a, s2'.mem.isAnon a = s2.mem.isAnon a := fun a =>
    congrFun (congrArg AtomSep.Effects.AllocVmPub.isAnon hallocVm) a
  have hnm_mp : inst.isMovprfx = false := isPureSeqInstr_isMovprfx hpure
  refine ownMtStateAuth_frag_update
    (hva' := by
      change UserVaMapped s2'.mem
      exact AtomSep.Effects.execInstPure_userVaMappedMem inst hva)
    (hsig' := mtSigStateInv_applyThreadSingle hts hsig hsim.os)
    (hrel := fun ff _ _ hmr => ?_)
    (hnoOwn := fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
    (hdit := fun ff hd => mtDitRel_applyThreadSingle hts hsim.dit (mtDitRel_mono_right hd))
    (hmon := fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr trivial)
    (hfpcr' := fun hfpcr => mtFpcrInv_applyThreadSingle hts hfpcr
      (AtomSep.execInstPure_fpcr_eq inst (fun rt heq => by subst heq; simp [isPureSeqInstr] at hpure)))
    (hmov' := fun hmov => mtMovprfxInv_applyThreadSingle hts hmov
      (AtomSep.execInstPure_pendingMovprfx_none inst (mtMovprfxInv_toThreadSingle hmov hts) hnm_mp))
    (hhw' := fun ff _ hhw =>
      mtHwMonRel_conc_preserved_swap
        (f := atTid tid (fragRegs (MachineRegs.ofState s_min) • rwMemFrag rwDom s_min.mem))
        (f' := atTid tid (fragRegs (MachineRegs.ofState s_min') • rwMemFrag rwDom s_min'.mem))
        (haddr := fun t => by
          by_cases ht : t = tid <;>
            simp [ht, atTid, toThreadCpu, fragRegs, AtomSep.fragRegsCore, rwMemFrag, AtomSep.ofLinuxCore])
        (hconc := fun t => by
          by_cases ht : t = tid <;>
            simp [ht, atTid, toThreadCpu, fragRegs, AtomSep.fragRegsCore, rwMemFrag, AtomSep.ofLinuxCore])
        (hzf := rfl) (hcf := rfl)
        (hz := AtomSep.execInstPure_zvaGranule inst s2)
        (hc := AtomSep.execInstPure_cacheLine inst s2)
        (hmon := exclMonPreservedOrCleared_applyThreadSingle hts hmon_eq)
        hhw (hcpu := AtomSep.execInstPure_cpu inst s2))
  have hts_mr := (mtMachineRelProp_threadSingle_iff hts _).mp hmr
  refine mtMachineRelProp_applyThreadSingle hts (mtMachineRelProp_mono_right hmr) ?_ ?_ ?_
  · have hs := hts_mr.2.1
    rw [projectTid_op, projectTid_atTid] at hs
    refine AtomSep.machineRelPropCore_upd_linux AtomSep.arm64LinuxCpuView
      (s := s2) (s' := s2')
      (rb := MachineRegs.ofState s_min) (rb' := MachineRegs.ofState s_min')
      (fPre := rwMemLinuxFrag rwDom s_min.mem) (fPost := rwMemLinuxFrag rwDom s_min'.mem)
      (hregs' := hsim.cpu.machineRegs.symm.trans (machineRegs_ofState_setReg31 _ s_min'))
      (htpidr := hsim.tpidr) (hexcl := hsim.exclFails)
      (hicache := fun a => AtomSep.execInstPure_icache_rank_mono inst s2 a)
      (hcodePost := fun _ _ h => by simp [rwMemLinuxFrag] at h) ?_ (projectTid tid ff) hs
    intro lbf hlin
    rcases hlin with ⟨hdata, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin, hstdout, hstderr,
      hfs, hvaSlots, hsa, hsas, hsm, hsp, hoom, hmp⟩
    have hos_lbf : ∀ m, (rwMemLinuxFrag rwDom m • lbf).os = lbf.os := fun _ => by
      change ({} : AtomSep.LinuxUR) • lbf.os = lbf.os
      exact UORA.unit_left_id
    have hos_eq : AtomSep.arm64LinuxCpuView.stateOs s2' = AtomSep.arm64LinuxCpuView.stateOs s2 := hsim.os
    have hva_eq : AtomSep.VaSlotsRelCore AtomSep.arm64LinuxCpuView.vaCfg s2'.mem
        (rwMemLinuxFrag rwDom s_min'.mem • lbf).os.vaSlots := by
      rw [hos_lbf s_min'.mem]
      have hvs : AtomSep.VaSlotsRelCore AtomSep.arm64LinuxCpuView.vaCfg s2.mem lbf.os.vaSlots := by
        change AtomSep.VaSlotsRelCore AtomSep.arm64LinuxCpuView.vaCfg s2.mem
          (rwMemLinuxFrag rwDom s_min.mem • lbf).os.vaSlots at hvaSlots
        rwa [hos_lbf s_min.mem] at hvaSlots
      exact AtomSep.vaSlotsRelCore_mono_mem hvs (fun a hp => by rw [hperm_vm a]; exact hp)
    refine ⟨?_, ?_, ?_,
      by simpa only [hos_lbf, hos_eq] using hbrk,
      by simpa only [hos_lbf, hos_eq] using hphys,
      by simpa only [hos_lbf, hos_eq] using hfds,
      by simpa only [hos_lbf, hos_eq] using hfdc,
      by simpa only [hos_lbf, hos_eq] using hstdin,
      by simpa only [hos_lbf, hos_eq] using hstdout,
      by simpa only [hos_lbf, hos_eq] using hstderr,
      by simpa only [hos_lbf, hos_eq] using hfs,
      hva_eq,
      by simpa only [hos_lbf, hos_eq] using hsa,
      by simpa only [hos_lbf, hos_eq] using hsas,
      by simpa only [hos_lbf, hos_eq] using hsm,
      by simpa only [hos_lbf, hos_eq] using hsp,
      by simpa only [hos_lbf] using hoom,
      fun p => by
        rw [hos_lbf s_min'.mem]
        exact AtomSep.mappedPageOptRel_mono_mapped
          (fun a hm => by show (s2'.mem.perm a).mapped = true; rw [hperm_vm a]; exact hm)
          (by simpa only [hos_lbf, AtomSep.arm64LinuxCpuView] using hmp p)⟩
    · intro a c hc
      change (rwMemLinuxFrag rwDom s_min'.mem).dataMem a • lbf.dataMem a = some c at hc
      cases ha : rwDom a with
      | true =>
        have hpre_cell : (rwMemLinuxFrag rwDom s_min.mem).dataMem a =
            some (.inr (.own 1, Iris.toAgree ⟨s_min.mem.read8 a⟩)) := by
          simp [rwMemLinuxFrag, ha]
        have hpost_cell : (rwMemLinuxFrag rwDom s_min'.mem).dataMem a =
            some (.inr (.own 1, Iris.toAgree ⟨s_min'.mem.read8 a⟩)) := by
          simp [rwMemLinuxFrag, ha]
        have hbf_none : lbf.dataMem a = none := by
          cases hl : lbf.dataMem a with
          | none => rfl
          | some cl =>
            have hc0 : (rwMemLinuxFrag rwDom s_min.mem • lbf).dataMem a =
                some ((Iris.Csum.inr (.own 1, Iris.toAgree ⟨s_min.mem.read8 a⟩) : AtomSep.DataCellUR) • cl) := by
              change (rwMemLinuxFrag rwDom s_min.mem).dataMem a • lbf.dataMem a = _
              rw [hpre_cell, hl]; rfl
            have hd0 := hdata a _ hc0
            have := (dataCellRel_rw_own1_frame_none (c_bf := some cl) rfl hd0).1
            cases this
        rw [hpost_cell, hbf_none] at hc
        cases hc
        obtain ⟨_, _, hp2, hlf2, hr8⟩ := hsim.mem.rw_agree a ha
        exact ⟨DFrac.valid_own.mpr (by decide : (1 : Qp).val ≤ 1), s_min'.mem.read8 a, rfl, hlf2, hr8, hp2⟩
      | false =>
        have hpost_none : (rwMemLinuxFrag rwDom s_min'.mem).dataMem a = none := by
          simp [rwMemLinuxFrag, ha]
        have hpre_none : (rwMemLinuxFrag rwDom s_min.mem).dataMem a = none := by
          simp [rwMemLinuxFrag, ha]
        rw [hpost_none] at hc
        have hc_pre : (rwMemLinuxFrag rwDom s_min.mem • lbf).dataMem a = some c := by
          change (rwMemLinuxFrag rwDom s_min.mem).dataMem a • lbf.dataMem a = some c
          rw [hpre_none]; exact hc
        have hd_pre := hdata a c hc_pre
        have hcell_eq : s2'.mem.cells a = s2.mem.cells a := hsim.frame a ha
        change AtomSep.DataCellRel s2.mem a c at hd_pre
        change AtomSep.DataCellRel s2'.mem a c
        cases c with
        | inl e =>
          cases e with
          | invalid => exact False.elim hd_pre
          | excl tag =>
            rcases tag with ⟨t⟩
            cases t with
            | uninit =>
              exact ⟨by unfold Mem.perm; rw [hcell_eq]; exact hd_pre.1,
                by unfold Mem.isLazyFree; rw [hcell_eq]; exact hd_pre.2⟩
            | protNone =>
              exact ⟨by unfold Mem.perm; rw [hcell_eq]; exact hd_pre.1,
                by unfold Mem.isLazyFree; rw [hcell_eq]; exact hd_pre.2⟩
            | protNoneZero =>
              exact ⟨by unfold Mem.perm; rw [hcell_eq]; exact hd_pre.1,
                by unfold Mem.read8; rw [hcell_eq]; exact hd_pre.2.1,
                by unfold Mem.isLazyFree; rw [hcell_eq]; exact hd_pre.2.2⟩
            | lazyFree =>
              exact by unfold AtomSep.DataCellRel Mem.perm; rw [hcell_eq]; exact hd_pre
        | invalid => exact False.elim hd_pre
        | inr p =>
          rcases p with ⟨dq, ag⟩
          rcases hd_pre with ⟨hdq, b, hag, hnlf, hr8, hperm⟩
          refine ⟨hdq, b, hag, ?_, ?_, ?_⟩
          · unfold Mem.isLazyFree; rw [hcell_eq]; exact hnlf
          · unfold Mem.read8; rw [hcell_eq]; exact hr8
          · cases dq <;> (unfold Mem.perm; rw [hcell_eq]; exact hperm)
    · intro a ag hag
      have hag_lbf : lbf.codeMem a = some ag := by
        change (none : Option AtomSep.CodeCellUR) • lbf.codeMem a = some ag at hag
        exact hag
      have hcode_pre := hcode a ag (by
        change (none : Option AtomSep.CodeCellUR) • lbf.codeMem a = some ag
        exact hag_lbf)
      rcases hcode_pre with ⟨b, rfl, hrx, hnlf, hr8⟩
      have hnrw : rwDom a = false := by
        cases ha : rwDom a with
        | false => rfl
        | true =>
          have hpc : (rwMemLinuxFrag rwDom s_min.mem).dataMem a =
              some (.inr (.own 1, Iris.toAgree ⟨s_min.mem.read8 a⟩)) := by
            simp [rwMemLinuxFrag, ha]
          cases hl : lbf.dataMem a with
          | none =>
            have hc0 : (rwMemLinuxFrag rwDom s_min.mem • lbf).dataMem a =
                some (.inr (.own 1, Iris.toAgree ⟨s_min.mem.read8 a⟩)) := by
              change (rwMemLinuxFrag rwDom s_min.mem).dataMem a • lbf.dataMem a = _
              rw [hpc, hl]; rfl
            have hpw : s2.mem.perm a = some Perm.rw :=
              (dataCellRel_rw_own1_frame_none (c_bf := none) rfl (hdata a _ hc0)).2.1
            change s2.mem.perm a = some Perm.rx at hrx
            rw [hrx] at hpw; cases hpw
          | some cl =>
            have hc0 : (rwMemLinuxFrag rwDom s_min.mem • lbf).dataMem a =
                some ((Iris.Csum.inr (.own 1, Iris.toAgree ⟨s_min.mem.read8 a⟩) : AtomSep.DataCellUR) • cl) := by
              change (rwMemLinuxFrag rwDom s_min.mem).dataMem a • lbf.dataMem a = _
              rw [hpc, hl]; rfl
            have := (dataCellRel_rw_own1_frame_none (c_bf := some cl) rfl (hdata a _ hc0)).1
            cases this
      have hcell_eq : s2'.mem.cells a = s2.mem.cells a := hsim.frame a hnrw
      change s2.mem.perm a = some Perm.rx at hrx
      change s2.mem.isLazyFree a = false at hnlf
      change s2.mem.read8 a = b at hr8
      refine ⟨b, rfl, by change s2'.mem.perm a = _; unfold Mem.perm; rw [hcell_eq]; exact hrx,
        by change s2'.mem.isLazyFree a = _; unfold Mem.isLazyFree; rw [hcell_eq]; exact hnlf,
        by change s2'.mem.read8 a = _; unfold Mem.read8; rw [hcell_eq]; exact hr8⟩
    · intro a ag hag
      rcases hanon a ag hag with ⟨rfl, himp, hns⟩
      exact ⟨rfl, fun hm => by
        change s2'.mem.isAnon a = true
        rw [hanon_vm a]
        exact himp (by change (s2.mem.perm a).mapped = true; rwa [← hperm_vm a]),
        by simpa only [hos_eq] using hns⟩
  · have hmon := hts_mr.2.2.2.2.1
    simpa [atTid, projectTid, toThreadCpu, fragRegs, AtomSep.fragRegsCore,
      rwMemFrag, AtomSep.ofLinuxCore] using hmon
  · have hhw := hts_mr.2.2.2.2.2.1
    rw [projectTid_op, projectTid_atTid] at hhw
    exact hhw

private theorem stepReaches_running_of_done {done : Arm64.State → Prop}
    (hdone_run : ∀ s, done s → s.status = .Running)
    {s : Arm64.State} (hsr : StepReaches Program.pureMem done s) :
    s.status = .Running := by
  cases hsr with
  | here hd => exact hdone_run _ hd
  | step hr _ _ => exact hr

/-- Forget any concrete LL/SC reservation token `exclMonAt tid r` to the wildcard token
    `exclMonAt tid none` via a frame-preserving update (zero `ownExclMonAuth` needed). -/
theorem exclMonAt_forget {Extra : Nat → Iris.GFunctor} {tid : Tid} {r : ExclRes} :
    exclMonAt (Extra := Extra) tid r ⊢ iprop(|==> exclMonAt tid none) := by
  unfold exclMonAt
  refine ownUCMRA_update 13 ExclMonGName ?_
  refine Iris.View.frag_update (R := ExclMonViewRel) fun _ a bf hrel t => ?_
  have ht := hrel t
  simp only [ExclMonFrag.op_atTid] at ht ⊢
  by_cases h : t = tid
  · subst h
    simp only [exclMonSingleton, ↓reduceIte] at ht ⊢
    cases hbf : bf.atTid t with
    | none => rw [hbf, optExclRes_op_none_l] at ht; rw [optExclRes_op_none_l]; exact ⟨ht.1, trivial⟩
    | some e => rw [hbf, optExclRes_some_op_some_l] at ht; exact False.elim ht
  · simp only [exclMonSingleton, h, ↓reduceIte, optExclRes_none_op_l] at ht ⊢
    exact ht

private theorem sep_pure_elim_l_u {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} {φ : Prop}
    (h : φ → Iris.BI.Entails P Q) : Iris.BI.Entails iprop(⌜φ⌝ ∗ P) Q :=
  sep_and.trans (pure_elim_left h)

private theorem pure_elim_keep_u {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} {φ : Prop}
    (h : Iris.BI.Entails P iprop(⌜φ⌝)) (hk : φ → Iris.BI.Entails P Q) : Iris.BI.Entails P Q :=
  (and_intro h .rfl).trans (pure_elim_left hk)

private theorem bupd_sep_combine_u {Extra : Nat → Iris.GFunctor} {P1 P2 Q1 Q2 : MtIPropFor Extra}
    (h1 : Iris.BI.Entails P1 iprop(|==> Q1)) (h2 : Iris.BI.Entails P2 iprop(|==> Q2)) :
    Iris.BI.Entails iprop(P1 ∗ P2) iprop(|==> (Q1 ∗ Q2)) :=
  (sep_mono h1 h2).trans (bupd_frame_right.trans ((bupd_mono bupd_frame_left).trans bupd_trans))

private theorem sep_rearr_step_in {Extra : Nat → Iris.GFunctor}
    {R TP RW RO TR EM MA SP TC BR EA : MtIPropFor Extra} :
    Iris.BI.Entails
      iprop((R ∗ TP ∗ RW ∗ RO ∗ TR ∗ EM) ∗ MA ∗ SP ∗ TC ∗ BR ∗ EA)
      iprop((MA ∗ R ∗ RW) ∗ (EA ∗ EM) ∗ (TC ∗ TR) ∗ TP ∗ RO ∗ SP ∗ BR) :=
  entails_of_eq_u (by ac_rfl)

private theorem sep_rearr_step_out {Extra : Nat → Iris.GFunctor}
    {MA R RW EA EM TC TR TP RO SP BR : MtIPropFor Extra} :
    Iris.BI.Entails
      iprop((MA ∗ R ∗ RW) ∗ (EA ∗ EM) ∗ (TC ∗ TR) ∗ TP ∗ RO ∗ SP ∗ BR)
      iprop((MA ∗ SP ∗ TC ∗ BR ∗ EA) ∗ (R ∗ TP ∗ RW ∗ RO ∗ TR ∗ EM)) :=
  entails_of_eq_u (by ac_rfl)

private theorem tpidr_eq_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {tp : BitVec 64}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragTpidr .discard tp))) :
    ts.tpidrEl0 = tp := by
  have hm := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
  rw [projectTid_atTid] at hm
  obtain ⟨_, hag⟩ := hm.2.1
  exact (congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag)).symm

private def fragCpuBits (c : CpuProfile) : MtMachineFrag :=
  { cpuBits := some (Iris.toAgree ⟨AtomSep.cpuProfileToBits c⟩) }

private theorem ownMtStateAuth_frag_hwMonRel {Extra : Nat → Iris.GFunctor}
    (ms : GhostMtState) (f : MtMachineFrag) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag f) ⊢
      (⌜MtHwMonRel .conc ms f⌝ : MtIPropFor Extra) := by
  unfold ownMtStateAuth ownMtFrag ownMachineRaw
  rw [← ownUCMRA_op 2 MachineGName _ _]
  refine (ownUCMRA_valid 2 MachineGName _).trans (Iris.BI.pure_mono fun hv => ?_)
  have h := (Iris.View.auth_one_op_frag_validN_iff (n := 0) (a := DiscreteVal.mk (ExecMode.conc, false, ms)) (b := f)).mp
    (hv.validN (n := 0))
  exact h.2.2.2.2.2.2.2

private theorem ownMtStateAuth_bupd_cpuBits {Extra : Nat → Iris.GFunctor} (ms : GhostMtState) :
    ownMtStateAuth (Extra := Extra) ms ⊢
      |==> iprop(ownMtStateAuth ms ∗ ownMtFrag (fragCpuBits ms.shared.cpu)) := by
  have hunit : ownMtStateAuth (Extra := Extra) ms = iprop(ownMtStateAuth ms ∗ ownMtFrag {}) := by
    rw [ownMtFrag_unit]
    exact (Iris.BI.BiEntails.to_eq Iris.BI.sep_emp).symm
  rw [hunit]
  unfold ownMtStateAuth ownMtFrag ownMachineRaw
  rw [← ownUCMRA_op 2 MachineGName _ _, ← ownUCMRA_op 2 MachineGName _ _]
  refine ownUCMRA_update 2 MachineGName ?_
  refine Iris.View.auth_one_op_frag_update (R := MtMachineViewRel) fun _ bf hvr => ?_
  rcases hvr with ⟨hva, hsig, hmr, hconc, _, hfpcr, hmov, hhw⟩
  rw [← MtMachineFrag.unit_eq, UORA.unit_left_id] at hmr hconc hhw
  let fz := fragCpuBits ms.shared.cpu
  have hth : ∀ t, (fz • bf).threads t = bf.threads t := fun t => UORA.unit_left_id
  have hlin : (fz • bf).linux = bf.linux := UORA.unit_left_id
  have hrx : ∀ a, (fz • bf).rxStage a = bf.rxStage a := fun _ => rfl
  have hcpu_ok : ∀ ag, (fz • bf).cpuBits = some ag → ag = Iris.toAgree ⟨AtomSep.cpuProfileToBits ms.shared.cpu⟩ := by
    intro ag hag
    change (some (Iris.toAgree (DiscreteVal.mk (AtomSep.cpuProfileToBits ms.shared.cpu))) : Option (Iris.Agree (DiscreteVal (BitVec 64)))) • bf.cpuBits = some ag at hag
    cases hc : bf.cpuBits with
    | none => rw [hc] at hag; injection hag with h; exact h.symm
    | some ag2 =>
      rw [hc] at hag; injection hag with h
      rw [hhw.2.2.2 ag2 hc, Iris.Agree.idemp] at h
      exact h.symm
  refine ⟨hva, hsig, ?_, fun _ => ⟨?_, ?_, ?_⟩, (fun ht => nomatch ht), hfpcr, hmov, ?_⟩
  · refine ⟨fun t hne => by rw [hth t] at hne ⊢; exact hmr.1 t hne,
      by rw [hlin]; exact hmr.2.1,
      by rw [hlin]; exact hmr.2.2.1,
      ⟨fun a ag hag => hmr.2.2.2.1.1 a ag (by rwa [hlin] at hag),
       fun a r hr => hmr.2.2.2.1.2 a r (by rwa [hrx a] at hr)⟩,
      hmr.2.2.2.2.1, hmr.2.2.2.2.2.1, ?_⟩
    cases hc : (fz • bf).cpuBits with
    | none => trivial
    | some ag => rw [hcpu_ok ag hc]; exact Iris.Agree.toAgree_valid
  · intro t; rw [hth t]; exact (hconc rfl).1 t
  · intro t hne; rw [hth t] at hne ⊢; exact (hconc rfl).2.1 t hne
  · intro t; rw [hth t]; exact (hconc rfl).2.2 t
  · refine ⟨⟨fun t => by rw [hth t]; exact hhw.1.1 t,
      fun t ts hts => by rw [hth t]; exact hhw.1.2.1 t ts hts,
      fun t => by rw [hth t]; exact hhw.1.2.2.1 t,
      fun t => by rw [hth t]; exact hhw.1.2.2.2 t⟩, hhw.2.1, hhw.2.2.1, hcpu_ok⟩

/-- Lift any minimal-state `StepReaches` execution directly into `{Extra}`-polymorphic
    `twpStop` at arbitrary mask `E`, threading `regsOwnAt`, persistent `fragTpidr .discard`,
    exclusive `rwMemFrag`, read-only/code frame `f_ro`, `erasedTrace`, and `exclMonAt`. -/
private theorem stepReaches_local_to_wpModeStop {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {rwDom roDom : BitVec 64 → Bool} {f_ro : MtMachineFrag}
    {F : MtIPropFor Extra}
    {done : Arm64.State → Prop}
    (hdone_run : ∀ s, done s → s.status = .Running)
    {s0 : Arm64.State}
    (hsr : StepReaches Program.pureMem done s0)
    (hs0_va : UserVaMapped s0.mem)
    (hs0_tbi0 : s0.tbi0 = false)
    (hs0_fpcr : s0.fpcr = 0#32)
    (hs0_mov : s0.sve.pendingMovprfx = none)
    (hf_ro_hw : ∀ ms, MtHwMonRel .conc ms f_ro → ms.shared.cpu = s0.cpu)
    (hrw_min : ∀ a, rwDom a = true → s0.mem.perm a = some Perm.rw ∧ s0.mem.isLazyFree a = false)
    (hro_min : ∀ a, rwDom a = false → roDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧ s0.mem.isLazyFree a = false)
    (hout_min : ∀ a, rwDom a = false → roDom a = false → s0.mem.cells a = none)
    (hro_agree : ∀ ms, MtMachineRelProp ms f_ro → ∀ a, rwDom a = false → roDom a = true →
      ms.shared.mem.read8 a = s0.mem.read8 a ∧
      ms.shared.mem.isLazyFree a = false ∧
      (ms.shared.mem.perm a).r = true ∧
      (s0.mem.perm a = some Perm.rx → ms.shared.mem.perm a = some Perm.rx ∧ ms.shared.icache a = .synced))
    (hfetch_pure : ∀ pc inst, Program.pureMem.fetchMem s0.mem pc = some inst → isPureSeqInstr inst = true)
    (r0 : ExclRes)
    (hcont : ∀ sf, done sf →
      (∀ a, rwDom a = true → sf.mem.perm a = some Perm.rw ∧ sf.mem.isLazyFree a = false) →
      iprop(F ∗
            regsOwnAt (Extra := Extra) tid (MachineRegs.ofState sf) ∗
            ownMtFrag (atTid tid (fragTpidr .discard sf.tpidrEl0)) ∗
            ownMtFrag (atTid tid (rwMemFrag rwDom sf.mem)) ∗
            ownMtFrag f_ro ∗
            erasedTrace ∗
            exclMonAt tid none) ⊢
        wpModeStop (Extra := Extra) m Program.pureMem stop tid E sf.pc) :
    iprop(F ∗
          regsOwnAt (Extra := Extra) tid (MachineRegs.ofState s0) ∗
          ownMtFrag (atTid tid (fragTpidr .discard s0.tpidrEl0)) ∗
          ownMtFrag (atTid tid (rwMemFrag rwDom s0.mem)) ∗
          ownMtFrag f_ro ∗
          erasedTrace ∗
          exclMonAt tid r0) ⊢
      wpModeStop (Extra := Extra) m Program.pureMem stop tid E s0.pc := by
  induction hsr generalizing r0 with
  | @here sf hd =>
    have hb :
        iprop(F ∗
              regsOwnAt (Extra := Extra) tid (MachineRegs.ofState sf) ∗
              ownMtFrag (atTid tid (fragTpidr .discard sf.tpidrEl0)) ∗
              ownMtFrag (atTid tid (rwMemFrag rwDom sf.mem)) ∗
              ownMtFrag f_ro ∗
              erasedTrace ∗
              exclMonAt tid r0) ⊢
          iprop(|==> (F ∗
                      regsOwnAt (Extra := Extra) tid (MachineRegs.ofState sf) ∗
                      ownMtFrag (atTid tid (fragTpidr .discard sf.tpidrEl0)) ∗
                      ownMtFrag (atTid tid (rwMemFrag rwDom sf.mem)) ∗
                      ownMtFrag f_ro ∗
                      erasedTrace ∗
                      exclMonAt tid none)) := by
      refine (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl exclMonAt_forget)))))).trans ?_
      exact (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl bupd_frame_left))))).trans
        ((sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl bupd_frame_left)))).trans
          ((sep_mono .rfl (sep_mono .rfl (sep_mono .rfl bupd_frame_left))).trans
            ((sep_mono .rfl (sep_mono .rfl bupd_frame_left)).trans
              ((sep_mono .rfl bupd_frame_left).trans bupd_frame_left))))
    exact (hb.trans (bupd_mono (hcont sf hd hrw_min))).trans (bupd_wpModeStop (Extra := Extra) (m := m))
  | @step s hrun hprog hnext ih =>
    -- Determine the fetched instruction in `s` (cannot be `none` or `SVC #0`).
    cases hfetch : Program.pureMem.fetchState s with
    | none =>
      exfalso
      have hsr_halt := hnext { s with status := .Halted } (Step.halt_unmapped hrun hfetch)
      have hrun_halt := stepReaches_running_of_done hdone_run hsr_halt
      cases hrun_halt
    | some inst =>
      have hfetchMem : Program.pureMem.fetchMem s.mem s.pc = some inst := by
        unfold CpuProgram.fetchState at hfetch
        split at hfetch
        · cases hfetch
        · exact hfetch
      have hpure : isPureSeqInstr inst = true := hfetch_pure s.pc inst hfetchMem
      have hnot_svc : inst ≠ .system false 0#16 := fun heq => by
        subst heq; simp [isPureSeqInstr] at hpure
      have hdet : inst.isDetPure = true := isPureSeqInstr_isDetPure hpure
      have hnm_mp : inst.isMovprfx = false := isPureSeqInstr_isMovprfx hpure
      have hstep_min : Step Program.pureMem s (execInstPure inst s) :=
        Step.exec hrun hfetch hnot_svc (by rw [AtomSep.execInst_eq_det hs0_mov hdet]; rfl)
      let s' := execInstPure inst s
      have hsr' : StepReaches Program.pureMem done s' := hnext s' hstep_min
      have hrun' : s'.status = .Running := stepReaches_running_of_done hdone_run hsr'
      -- Step `wpModeStop m` via `wpModeStop_fold` + `wpOneStepModeStop_tot_intro_running`
      -- (framing `F` outside via `wpOneStepModeStop_frame_r` and lifting `.tot` to `.div` via `wpOneStepModeStop_div_of_tot`).
      refine Iris.BI.Entails.trans ?_ (wpModeStop_fold (Extra := Extra) (m := m))
      suffices htot_wand :
          iprop(regsOwnAt (Extra := Extra) tid (MachineRegs.ofState s) ∗
                ownMtFrag (atTid tid (fragTpidr .discard s.tpidrEl0)) ∗
                ownMtFrag (atTid tid (rwMemFrag rwDom s.mem)) ∗
                ownMtFrag f_ro ∗ erasedTrace ∗ exclMonAt tid r0) ⊢
            wpOneStepModeStop .tot Program.pureMem stop (wpModeStop m Program.pureMem stop) tid E s.pc
              (fun tn => iprop(F -∗ threadContOf m (wpModeStop m Program.pureMem stop) tid E tn)) by
        have htot :
            iprop(F ∗
                  regsOwnAt (Extra := Extra) tid (MachineRegs.ofState s) ∗
                  ownMtFrag (atTid tid (fragTpidr .discard s.tpidrEl0)) ∗
                  ownMtFrag (atTid tid (rwMemFrag rwDom s.mem)) ∗
                  ownMtFrag f_ro ∗ erasedTrace ∗ exclMonAt tid r0) ⊢
              wpOneStepModeStop .tot Program.pureMem stop (wpModeStop m Program.pureMem stop) tid E s.pc
                (threadContOf m (wpModeStop m Program.pureMem stop) tid E) := by
          refine sep_comm.mp.trans ((sep_mono htot_wand .rfl).trans ?_)
          refine wpOneStepModeStop_frame_r.trans ?_
          exact wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => wand_elim .rfl
        cases m with
        | tot => exact htot
        | div =>
          exact wpOneStepModeStop_div_of_tot htot sep_emp.mpr fun _ =>
            sep_elim_right.trans sep_elim_left
      refine wpOneStepModeStop_tot_intro_running fun ms os ts tr hwf hge hl hts_run hts_pc haw => ?_
      have hts : ms.threads tid = some ts := by simp [GhostMtState.threads, hl]
      have hos_eq : (ms.osTid tid).getD tid = os := by simp [GhostMtState.osTid, hl]
      have hts_os : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hts_run).2.2
      -- Extract pure agreement facts from `ownMtStateAuth ms` + our 4 machine fragments.
      have hregs_fact :
          iprop((regsOwnAt (Extra := Extra) tid (MachineRegs.ofState s) ∗
                 ownMtFrag (atTid tid (fragTpidr .discard s.tpidrEl0)) ∗
                 ownMtFrag (atTid tid (rwMemFrag rwDom s.mem)) ∗
                 ownMtFrag f_ro ∗ erasedTrace ∗ exclMonAt tid r0) ∗
                ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
                (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
                blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
            ⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧
             MachineRegs.ofState (ms.toThreadSingle ts) = MachineRegs.ofState s ∧
             ts.tpidrEl0 = s.tpidrEl0 ∧
             MemLocalAgree rwDom roDom s.mem ms.shared.mem ∧
             MtMachineRelProp ms f_ro⌝ := by
        have hpick :
            iprop((regsOwnAt (Extra := Extra) tid (MachineRegs.ofState s) ∗
                   ownMtFrag (atTid tid (fragTpidr .discard s.tpidrEl0)) ∗
                   ownMtFrag (atTid tid (rwMemFrag rwDom s.mem)) ∗
                   ownMtFrag f_ro ∗ erasedTrace ∗ exclMonAt tid r0) ∗
                  ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
                  (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
                  blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
              iprop(ownMtStateAuth ms ∗
                    ownMtFrag ((atTid tid (fragRegs (MachineRegs.ofState s)) •
                                atTid tid (fragTpidr .discard s.tpidrEl0)) •
                               (atTid tid (rwMemFrag rwDom s.mem) • f_ro))) := by
          refine (sep_mono ?_ sep_elim_left).trans sep_comm.mp
          rw [regsOwnAt_eq, ownMtFrag_op, ownMtFrag_op, ownMtFrag_op]
          refine (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl sep_elim_left)))).trans ?_
          -- `(A ∗ B ∗ C ∗ D ∗ E)` with `E` dropped -> `(A ∗ B) ∗ (C ∗ D)`
          refine sep_assoc.mpr.trans (sep_mono .rfl ?_)
          exact sep_mono .rfl sep_elim_left
        refine hpick.trans ((ownMtStateAuth_frag_agree ms _).trans (pure_mono fun ⟨hva, hsig, hmr⟩ => ?_))
        have hmr1 := mtMachineRelProp_mono_left hmr
        have hmr2 := mtMachineRelProp_mono_right hmr
        have hmr_regs := mtMachineRelProp_mono_left hmr1
        have hmr_tp := mtMachineRelProp_mono_right hmr1
        have hmr_rw := mtMachineRelProp_mono_left hmr2
        have hmr_ro := mtMachineRelProp_mono_right hmr2
        refine ⟨hva, hsig, regs_eq_of_mtRel hts hmr_regs, tpidr_eq_of_mtRel hts hmr_tp, ?_, hmr_ro⟩
        refine ⟨fun a ha => ?_, hro_min,
          fun a hnrw hro => let ⟨hr8, hlf, hpr, hrx⟩ := hro_agree ms hmr_ro a hnrw hro; ⟨hr8, hlf, hpr, fun h => (hrx h).1⟩,
          hout_min⟩
        obtain ⟨hp1, hlf1⟩ := hrw_min a ha
        obtain ⟨hp2, hlf2, hr8⟩ := rwMemFrag_agree hts hmr_rw a ha
        exact ⟨hp1, hlf1, hp2, hlf2, hr8⟩
      refine pure_elim_keep_u hregs_fact fun ⟨hva, hsig, hregs_eq, htp_eq, hmem_agree, hmr_ro⟩ => ?_
      have hfpcr_fact :
          iprop((regsOwnAt (Extra := Extra) tid (MachineRegs.ofState s) ∗
                 ownMtFrag (atTid tid (fragTpidr .discard s.tpidrEl0)) ∗
                 ownMtFrag (atTid tid (rwMemFrag rwDom s.mem)) ∗
                 ownMtFrag f_ro ∗ erasedTrace ∗ exclMonAt tid r0) ∗
                ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
                (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
                blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
            ⌜MtFpcrInv ms⌝ :=
        (sep_elim_right.trans sep_elim_left).trans (ownMtStateAuth_fpcrInv ms)
      refine pure_elim_keep_u hfpcr_fact fun hfpcr_ms => ?_
      have hmov_fact :
          iprop((regsOwnAt (Extra := Extra) tid (MachineRegs.ofState s) ∗
                 ownMtFrag (atTid tid (fragTpidr .discard s.tpidrEl0)) ∗
                 ownMtFrag (atTid tid (rwMemFrag rwDom s.mem)) ∗
                 ownMtFrag f_ro ∗ erasedTrace ∗ exclMonAt tid r0) ∗
                ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
                (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
                blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
            ⌜MtMovprfxInv ms⌝ :=
        (sep_elim_right.trans sep_elim_left).trans (ownMtStateAuth_movprfxInv ms)
      refine pure_elim_keep_u hmov_fact fun hmov_ms => ?_
      have hhw_ro_fact :
          iprop((regsOwnAt (Extra := Extra) tid (MachineRegs.ofState s) ∗
                 ownMtFrag (atTid tid (fragTpidr .discard s.tpidrEl0)) ∗
                 ownMtFrag (atTid tid (rwMemFrag rwDom s.mem)) ∗
                 ownMtFrag f_ro ∗ erasedTrace ∗ exclMonAt tid r0) ∗
                ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
                (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
                blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
            ⌜MtHwMonRel .conc ms f_ro⌝ := by
        have hpick :
            iprop((regsOwnAt (Extra := Extra) tid (MachineRegs.ofState s) ∗
                   ownMtFrag (atTid tid (fragTpidr .discard s.tpidrEl0)) ∗
                   ownMtFrag (atTid tid (rwMemFrag rwDom s.mem)) ∗
                   ownMtFrag f_ro ∗ erasedTrace ∗ exclMonAt tid r0) ∗
                  ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
                  (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
                  blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
              iprop(ownMtStateAuth ms ∗ ownMtFrag f_ro) := by
          refine (sep_mono ?_ sep_elim_left).trans sep_comm.mp
          exact sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))
        exact hpick.trans (ownMtStateAuth_frag_hwMonRel ms f_ro)
      refine pure_elim_keep_u hhw_ro_fact fun hhw_ro => ?_
      have hcpu_eq := hf_ro_hw ms hhw_ro
      -- Build `SimStep` on `s1_adj = setReg31 (ts.regs.regs 31#5) s` vs `ms.toThreadSingle ts`.
      let s1_adj := setReg31 (ts.regs.regs 31#5) s
      let s2 := ms.toThreadSingle ts
      have hcpu : SameCpu s1_adj s2 :=
        sameCpu_setReg31_of_machineRegs hregs_eq hts_pc htp_eq
          ((mtFpcrInv_toThreadSingle hfpcr_ms hts).trans hs0_fpcr.symm)
          hcpu_eq (hts_run.trans hrun.symm)
      have hadj_exec : execInstPure inst s1_adj = setReg31 (ts.regs.regs 31#5) s' :=
        execInstPure_setReg31 inst (ts.regs.regs 31#5) s hpure
      have hrun1'_adj : (execInstPure inst s1_adj).status = .Running := by
        rw [hadj_exec]; exact hrun'
      have hsim0 : SimStep rwDom roDom s1_adj s2 (execInstPure inst s1_adj) (execInstPure inst s2) :=
        execInstPure_local_agree hpure hcpu hmem_agree hs0_va hs0_tbi0 hrun1'_adj
      have hsim : SimStep rwDom roDom s1_adj s2 (setReg31 (ts.regs.regs 31#5) s') (execInstPure inst s2) := by
        rwa [hadj_exec] at hsim0
      have hfetchMem2 : Program.pureMem.fetchMem ms.shared.mem ts.pc = some inst := by
        rw [hts_pc]; exact memLocalAgree_fetchMem hmem_agree hfetchMem
      have hsync2 : (ms.toThreadSingle ts).allIcacheSynced ts.pc 4 = true := by
        have hrx4 := memLocalAgree_fetchMem_rx hmem_agree hfetchMem
        have hsync_i : ∀ i < 4, ms.shared.icache (ts.pc + BitVec.ofNat 64 i) = .synced := by
          intro i hi
          rw [hts_pc]
          obtain ⟨hnrw, hro, hrx⟩ := hrx4 i hi
          exact ((hro_agree ms hmr_ro _ hnrw hro).2.2.2 hrx).2
        have h0 : ms.shared.icache ts.pc = .synced := by simpa using hsync_i 0 (by decide)
        have h1 : ms.shared.icache (ts.pc + 1#64) = .synced := hsync_i 1 (by decide)
        have h2 : ms.shared.icache (ts.pc + 1#64 + 1#64) = .synced := by
          have e : ts.pc + 1#64 + 1#64 = ts.pc + 2#64 := by bv_omega
          rw [e]; exact hsync_i 2 (by decide)
        have h3 : ms.shared.icache (ts.pc + 1#64 + 1#64 + 1#64) = .synced := by
          have e : ts.pc + 1#64 + 1#64 + 1#64 = ts.pc + 3#64 := by bv_omega
          rw [e]; exact hsync_i 3 (by decide)
        simp [CpuState.allIcacheSynced, MtState.toThreadSingle, h0, h1, h2, h3]
      have hfetch2 : Program.pureMem.fetchState (ms.toThreadSingle ts) = some inst := by
        unfold CpuProgram.fetchState
        have hpc2 : (ms.toThreadSingle ts).pc = ts.pc := rfl
        have hmem2 : (ms.toThreadSingle ts).mem = ms.shared.mem := rfl
        rw [hpc2, hmem2, hsync2, hfetchMem2]; rfl
      have hts_mov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
      have hstep_mt : MtStep Program.pureMem ms.ms os (execThreadPure ms.ms os ts inst) :=
        MtStep.exec hge hts_os hts_run haw hfetch2 hnot_svc
          (by rw [AtomSep.execInst_eq_det hts_mov hdet]; rfl)
      -- Construct `newMon, invOthers` witness for `execThreadPure`.
      obtain ⟨newMon, invOthers, hmon_eq, hms'_eq, hmem_ro⟩ := execThreadPure_apply_spec ms.ms os ts hpure
      let ms1 : GhostMtState := ms.applyThreadSingle tid ts (execInstPure inst s2) newMon invOthers
      have hms1_ms : ms1.ms = execThreadPure ms.ms os ts inst := by
        simp [ms1, GhostMtState.applyThreadSingle, hos_eq, hms'_eq, s2]
      -- Step exists, and any `MtStep` equals `execThreadPure ms.ms os ts inst`.
      refine emp_sep.mpr.trans (sep_mono (pure_intro ⟨execThreadPure ms.ms os ts inst, hstep_mt⟩) ?_)
      refine forall_intro fun ms'_raw => wand_intro ?_
      refine sep_comm.mp.trans (sep_pure_elim_l_u fun hmt => ?_)
      have hms'_det : ms'_raw = execThreadPure ms.ms os ts inst :=
        mtStep_exec_inv hts_os haw hfetch2 hnot_svc hmt hts_mov (AtomSep.execInstCore_eq_det hdet)
          (fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
          (mtStateWfU_sigTrampolineDepth hwf hts)
      subst hms'_det
      -- Verify all invariants for `s'` so `ih` applies!
      have hrw_min' : ∀ a, rwDom a = true → s'.mem.perm a = some Perm.rw ∧ s'.mem.isLazyFree a = false :=
        fun a ha => let ⟨hp1, hlf1, _⟩ := hsim.mem.rw_agree a ha; ⟨hp1, hlf1⟩
      have hro_min' : ∀ a, rwDom a = false → roDom a = true →
          (s'.mem.perm a = some Perm.rx ∨ s'.mem.perm a = some Perm.ro) ∧ s'.mem.isLazyFree a = false :=
        hsim.mem.ro_min_perm
      have hout_min' : ∀ a, rwDom a = false → roDom a = false → s'.mem.cells a = none :=
        hsim.mem.out_none
      have hro_bytes_eq : ∀ a, rwDom a = false → roDom a = true →
          s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.perm a = s.mem.perm a := by
        intro a hnrw hro
        have hperm1 : s'.mem.perm a = s.mem.perm a :=
          congrFun (congrArg AtomSep.Effects.AllocVmPub.perm (AtomSep.Effects.execInstPure_allocVmPub inst s)) a
        have hr_new : (execInstPure inst s2).mem.read8 a = s'.mem.read8 a :=
          (hsim.mem.ro_real a hnrw hro).1
        have hr_old := (hmem_agree.ro_real a hnrw hro).1
        have hc2 := hsim.frame a hnrw
        have hr2_eq : (execInstPure inst s2).mem.read8 a = s2.mem.read8 a := by
          unfold Mem.read8; rw [hc2]
        exact ⟨hr_new.symm.trans (hr2_eq.trans hr_old), hperm1⟩
      have hro_agree' : ∀ ms1, MtMachineRelProp ms1 f_ro → ∀ a, rwDom a = false → roDom a = true →
          ms1.shared.mem.read8 a = s'.mem.read8 a ∧
          ms1.shared.mem.isLazyFree a = false ∧
          (ms1.shared.mem.perm a).r = true ∧
          (s'.mem.perm a = some Perm.rx → ms1.shared.mem.perm a = some Perm.rx ∧ ms1.shared.icache a = .synced) := by
        intro ms1 hrel1 a hnrw hro
        obtain ⟨hr8, hlf, hpr, hrx⟩ := hro_agree ms1 hrel1 a hnrw hro
        obtain ⟨hb_eq, hp_eq⟩ := hro_bytes_eq a hnrw hro
        exact ⟨hr8.trans hb_eq.symm, hlf, hpr, fun h => hrx (hp_eq ▸ h)⟩
      have hfetch_pure' : ∀ pc inst1, Program.pureMem.fetchMem s'.mem pc = some inst1 →
          isPureSeqInstr inst1 = true := by
        intro pc inst1 hf1
        have hsame_fetch : Program.pureMem.fetchMem s'.mem pc = Program.pureMem.fetchMem s.mem pc := by
          unfold CpuProgram.fetchMem
          by_cases hpc4 : pc.toNat % 4 ≠ 0
          · simp [hpc4]
          · simp only [hpc4, ↓reduceIte]
            have hp_eq : ∀ a, s'.mem.perm a = s.mem.perm a := fun a =>
              congrFun (congrArg AtomSep.Effects.AllocVmPub.perm (AtomSep.Effects.execInstPure_allocVmPub inst s)) a
            have hce_eq : s'.mem.canExec pc 4 = s.mem.canExec pc 4 := by
              simp only [Mem.canExec, Mem.allPerm, hp_eq]
            rw [hce_eq]
            cases hce : s.mem.canExec pc 4 with
            | false => rfl
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hrx_r8 : ∀ a, (s.mem.perm a).x = true → s'.mem.read8 a = s.mem.read8 a := by
                intro a hx
                have hnrw : rwDom a = false := by
                  cases ha : rwDom a with
                  | false => rfl
                  | true =>
                    have hpw := (hrw_min a ha).1
                    rw [hpw] at hx; cases hx
                have hro : roDom a = true := by
                  cases ho : roDom a with
                  | true => rfl
                  | false =>
                    have hnone := hout_min a hnrw ho
                    have hp : s.mem.perm a = none := by unfold Mem.perm; rw [hnone]
                    rw [hp] at hx; cases hx
                exact (hro_bytes_eq a hnrw hro).1
              simp only [Mem.canExec, Mem.allPerm, Bool.and_eq_true] at hce
              have e0 : pc + 0#64 = pc := by bv_omega
              have e2 : pc + 2#64 = pc + 1#64 + 1#64 := by bv_omega
              have e3 : pc + 3#64 = pc + 1#64 + 1#64 + 1#64 := by bv_omega
              unfold Mem.read32
              rw [e0, e2, e3, hrx_r8 _ hce.1, hrx_r8 _ hce.2.1, hrx_r8 _ hce.2.2.1, hrx_r8 _ hce.2.2.2.1]
        rw [hsame_fetch] at hf1
        exact hfetch_pure pc inst1 hf1
      have htp_s' : s'.tpidrEl0 = s.tpidrEl0 := by
        have h1 : (setReg31 (ts.regs.regs 31#5) s').tpidrEl0 = (execInstPure inst s2).tpidrEl0 :=
          hsim.cpu.tpidr
        exact h1.trans (hsim.tpidr.trans htp_eq)
      have hs'_va : UserVaMapped s'.mem := AtomSep.Effects.execInstPure_userVaMappedMem inst hs0_va
      have hs'_tbi0 : s'.tbi0 = false := hsim.tbi0_1.trans hs0_tbi0
      have hs'_fpcr : s'.fpcr = 0#32 :=
        (AtomSep.execInstPure_fpcr_eq inst (fun rt heq => by subst heq; simp [isPureSeqInstr] at hpure)).trans hs0_fpcr
      have hs'_mov : s'.sve.pendingMovprfx = none :=
        AtomSep.execInstPure_pendingMovprfx_none inst hs0_mov hnm_mp
      have hf_ro_hw' : ∀ ms1, MtHwMonRel .conc ms1 f_ro → ms1.shared.cpu = s'.cpu := fun ms1 h => by
        rw [AtomSep.execInstPure_cpu]
        exact hf_ro_hw ms1 h
      have hcont_ih := ih s' hstep_min hs'_va hs'_tbi0 hs'_fpcr hs'_mov hf_ro_hw' hrw_min' hro_min' hout_min' hro_agree' hfetch_pure' none
      -- Combine the 3 updates: `ownMtStateAuth_update_rwLocal`, `exclMon_step_apply`, and `traceChan_erased_bupd`.
      have hupd_auth := ownMtStateAuth_update_rwLocal (Extra := Extra) (newMon := newMon) (invOthers := invOthers) hts hpure hmon_eq hva hsig hsim
      have hupd_mon := AtomSep.MtIris.exclMon_step_apply (Extra := Extra) (ms := ms) (tid := tid) (ts := ts)
        (s' := execInstPure inst s2) (newMon := newMon) (invOthers := invOthers) (r := r0) hmem_ro
      have hupd_tr :
          iprop((∃ rem : Nat, ownTraceChanAuth (Extra := Extra) tr rem) ∗ erasedTrace) ⊢
            iprop(|==> ((∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects Program.pureMem ms.ms os (execThreadPure ms.ms os ts inst)) rem') ∗
                        erasedTrace)) := by
        refine sep_exists_right.mp.trans (exists_elim fun rem => ?_)
        exact traceChan_erased_bupd tr _ rem
      have hrearr_in := sep_rearr_step_in (Extra := Extra)
        (R := regsOwnAt tid (MachineRegs.ofState s))
        (TP := ownMtFrag (atTid tid (fragTpidr .discard s.tpidrEl0)))
        (RW := ownMtFrag (atTid tid (rwMemFrag rwDom s.mem)))
        (RO := ownMtFrag f_ro) (TR := erasedTrace) (EM := exclMonAt tid r0)
        (MA := ownMtStateAuth ms) (SP := ownSpawnAuth (mtIsMultiThreaded ms))
        (TC := iprop(∃ rem : Nat, ownTraceChanAuth tr rem))
        (BR := blockedRegsPoolU ms (ms.nextTid - 1)) (EA := ownExclMonAuth ms)
      have hupd_all :=
        bupd_sep_combine_u hupd_auth
          (bupd_sep_combine_u hupd_mon
            (bupd_sep_combine_u hupd_tr (bupd_intro (P := iprop(
              ownMtFrag (Extra := Extra) (atTid tid (fragTpidr .discard s.tpidrEl0)) ∗
              ownMtFrag f_ro ∗
              ownSpawnAuth (mtIsMultiThreaded ms) ∗
              blockedRegsPoolU ms (ms.nextTid - 1))))))
      refine hrearr_in.trans (hupd_all.trans (bupd_mono ?_))
      refine Entails.trans ?_ (exists_intro ms1)
      refine emp_sep.mpr.trans (sep_mono (pure_intro ⟨hms1_ms, ghostMtStepRel_applyThreadSingle ms tid ts (execInstPure inst s2) newMon invOthers⟩) ?_)
      have hrun2' : (execInstPure inst s2).status = .Running := hsim.cpu.status.symm.trans hrun'
      have hpc2' : (execInstPure inst s2).pc = s'.pc := hsim.cpu.pc.symm
      rw [show threadNextU ms1 tid = .runnable s'.pc by
            rw [threadNextU_applyThreadSingle_running hge hrun2', hpc2'],
          threadContOf_runnable]
      have hnext_lt : ¬ ms1.nextTid > ms.nextTid := Nat.lt_irrefl ms.nextTid
      rw [ite_eq_right hnext_lt]
      have hrearr_out := sep_rearr_step_out (Extra := Extra)
        (MA := ownMtStateAuth ms1)
        (R := regsOwnAt tid (MachineRegs.ofState s'))
        (RW := ownMtFrag (atTid tid (rwMemFrag rwDom s'.mem)))
        (EA := ownExclMonAuth ms1)
        (EM := exclMonAt tid none)
        (TC := iprop(∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects Program.pureMem ms.ms os (execThreadPure ms.ms os ts inst)) rem'))
        (TR := erasedTrace)
        (TP := ownMtFrag (atTid tid (fragTpidr .discard s.tpidrEl0)))
        (RO := ownMtFrag f_ro)
        (SP := ownSpawnAuth (mtIsMultiThreaded ms))
        (BR := blockedRegsPoolU ms (ms.nextTid - 1))
      refine hrearr_out.trans ?_
      rw [← htp_s']
      refine sep_mono ?_ ?_
      · refine (sep_mono .rfl (sep_mono .rfl sep_exists_right.mp)).trans ?_
        refine (sep_mono .rfl sep_exists_left.mp).trans (sep_exists_left.mp.trans (exists_elim fun rem' => ?_))
        exact mtStateInterpStop_applyThreadSingle_running hwf hge hts hts_run haw hrun2'
      · refine sep_emp.mpr.trans (sep_mono (wand_intro (sep_comm.mp.trans hcont_ih)) ?_)
        exact sep_emp.mpr.trans (sep_mono (wokenRegsPoolU_applyThreadSingle (ms := ms) (tid := tid) (ts := ts) (s' := execInstPure inst s2) (newMon := newMon) (invOthers := invOthers)) .rfl)

/-! ## 4. `MtWorld` ↔ `GroundHeap` / `memPool` Building Blocks -/

/-- Thread-independent `MtWorld` byte-range points-to assertion (`addr ↦[dq] bs`),
    definitionally identical to `ownMtFrag (atTid mainTid (fragPtsTo addr dq bs))`. -/
abbrev mtPtsToBytes {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8)) : MtIPropFor Extra :=
  ownMtFrag (Extra := Extra) (atTid mainTid (fragPtsTo addr dq bs))

/-- Thread-independent `MtWorld` uninitialized writable byte-range assertion (e.g. stack scratch). -/
abbrev mtPtsToUninit {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (len : Nat) : MtIPropFor Extra :=
  ownMtFrag (Extra := Extra) (atTid mainTid (fragPtsToUninit addr len))

/-- Thread-independent `MtWorld` executable code-bytes assertion. -/
abbrev mtCodeBytes {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) : MtIPropFor Extra :=
  ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt addr bs))

theorem atTid_fragPtsToUninit_eq (t1 t2 : Tid) (addr : BitVec 64) (len : Nat) :
    atTid t1 (fragPtsToUninit addr len) = atTid t2 (fragPtsToUninit addr len) := by
  apply MtMachineFrag.ext
  · funext t
    simp only [atTid]
    have hcpu : toThreadCpu (fragPtsToUninit addr len) = {} := rfl
    simp [hcpu]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem mtPtsToBytes_eq_atTid {Extra : Nat → Iris.GFunctor} (tid : Tid)
    (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8)) :
    mtPtsToBytes (Extra := Extra) addr dq bs = ownMtFrag (atTid tid (fragPtsTo addr dq bs)) := by
  unfold mtPtsToBytes; rw [atTid_fragPtsTo_eq mainTid tid]

theorem mtPtsToUninit_eq_atTid {Extra : Nat → Iris.GFunctor} (tid : Tid)
    (addr : BitVec 64) (len : Nat) :
    mtPtsToUninit (Extra := Extra) addr len = ownMtFrag (atTid tid (fragPtsToUninit addr len)) := by
  unfold mtPtsToUninit; rw [atTid_fragPtsToUninit_eq mainTid tid]

theorem mtCodeBytes_eq_atTid {Extra : Nat → Iris.GFunctor} (tid : Tid)
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    mtCodeBytes (Extra := Extra) addr bs = ownMtFrag (atTid tid (fragCodeAt addr bs)) := by
  unfold mtCodeBytes; rw [atTid_fragCodeAt_eq mainTid tid]

instance instTimelessMtPtsToBytes {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8)) :
    Timeless (mtPtsToBytes (Extra := Extra) addr dq bs) :=
  instTimelessOwnUCMRA 2 MachineGName (◯V (atTid mainTid (fragPtsTo addr dq bs)))

instance instTimelessMtPtsToUninit {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (len : Nat) :
    Timeless (mtPtsToUninit (Extra := Extra) addr len) :=
  instTimelessOwnUCMRA 2 MachineGName (◯V (atTid mainTid (fragPtsToUninit addr len)))

instance instTimelessMtCodeBytes {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    Timeless (mtCodeBytes (Extra := Extra) addr bs) :=
  instTimelessOwnUCMRA 2 MachineGName (◯V (atTid mainTid (fragCodeAt addr bs)))

instance instPersistentMtCodeBytes {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    Persistent (mtCodeBytes (Extra := Extra) addr bs) where
  persistent := by
    haveI : ORA.CoreId (atTid mainTid (fragCodeAt addr bs)) := by
      refine ⟨congrArg some (MtMachineFrag.ext ?_ ?_ ?_)⟩
      · funext t
        change ORA.core (if t == mainTid then toThreadCpu (fragCodeAt addr bs) else {}) =
          if t == mainTid then toThreadCpu (fragCodeAt addr bs) else {}
        split <;> exact ThreadCpuFrag.ext rfl rfl rfl rfl rfl rfl rfl rfl
      · refine AtomSep.LinuxMemFrag.ext rfl (funext fun a => ?_) rfl
        change ORA.core ((fragCodeAt addr bs).codeMem a) = (fragCodeAt addr bs).codeMem a
        cases (fragCodeAt addr bs).codeMem a <;> rfl
      · funext a; rfl
    haveI : ORA.CoreId (◯V (atTid mainTid (fragCodeAt addr bs)) : MtMachineUR) :=
      Iris.View.instCoreIdFrag
    exact (ownUCMRA_coreId_pers 2 MachineGName _).trans affinely_elim

/-- Extract a single persistent `codeWord` at `pl.atomAddr atom.id + off` from a loaded
    code-atom slice `mtCodeBytes (pl.atomAddr atom.id) slice`. -/
theorem codeAtom_codeWord_at {Extra : Nat → Iris.GFunctor}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {w : BitVec 32}
    (hlen : slice.length ≤ 2 ^ 64)
    (hoff : off + 4 ≤ slice.length)
    (hbytes : ∀ (i : Nat) (hi : i < 4),
      slice[off + i]'(by omega) = (leBytes32 w)[i]'hi) :
    mtCodeBytes (Extra := Extra) (pl.atomAddr atom.id) slice ⊢
      codeWord (pl.atomAddr atom.id + BitVec.ofNat 64 off) w := by
  rw [codeWord_eq]
  unfold mtCodeBytes
  have hsplit : atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice) =
      atTid mainTid (fragCodeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 w)) •
      atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice) := by
    apply MtMachineFrag.ext
    · funext t
      simp only [MtMachineFrag.op_threads, atTid]
      have h1 : toThreadCpu (fragCodeAt (pl.atomAddr atom.id) slice) = {} := rfl
      have h2 : toThreadCpu (fragCodeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 w)) = {} := rfl
      by_cases ht : t = mainTid <;> simp [ht, h1, h2] <;> exact UORA.unit_left_id.symm
    · apply AtomSep.LinuxMemFrag.ext
      · funext a; rfl
      · funext a
        change (fragCodeAt (pl.atomAddr atom.id) slice).codeMem a =
          (fragCodeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 w)).codeMem a •
          (fragCodeAt (pl.atomAddr atom.id) slice).codeMem a
        have hlen4 : (leBytes32 w).length ≤ 2 ^ 64 := by rw [leBytes32_length]; decide
        simp only [fragCodeAt, hlen, ↓reduceIte, leBytes32_length]
        by_cases h1 : (a - (pl.atomAddr atom.id + BitVec.ofNat 64 off)).toNat < 4
        · have hidx : (a - pl.atomAddr atom.id).toNat = off + (a - (pl.atomAddr atom.id + BitVec.ofNat 64 off)).toNat := by
            have ha_eq : a - pl.atomAddr atom.id =
                BitVec.ofNat 64 off + (a - (pl.atomAddr atom.id + BitVec.ofNat 64 off)) := by bv_omega
            rw [ha_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have h2 : (a - pl.atomAddr atom.id).toNat < slice.length := by omega
          simp only [h1, h2, ↓reduceDIte]
          have hbe := hbytes (a - (pl.atomAddr atom.id + BitVec.ofNat 64 off)).toNat h1
          have heq_b : slice[(a - pl.atomAddr atom.id).toNat]'h2 =
              (leBytes32 w)[(a - (pl.atomAddr atom.id + BitVec.ofNat 64 off)).toNat]'(by rw [leBytes32_length]; exact h1) := by
            simp only [hidx]; exact hbe
          rw [heq_b]
          simp only [show 4 ≤ 2 ^ 64 by decide, ↓reduceIte]
          exact congrArg some Iris.Agree.idemp.symm
        · simp only [h1, ↓reduceDIte]; rfl
      · rfl
    · funext a; rfl
    · rfl
    · rfl
    · rfl
  rw [hsplit, ownMtFrag_op]
  exact sep_elim_left

/-! ### `rwMemFrag` Conversions, Uninit Materialization, & `minimalMem` -/

private theorem rwMemFrag_false (m : Memory) :
    rwMemFrag (fun _ => false) m = {} := by
  apply AtomSep.MachineFragCore.ext <;> rfl

private theorem rwMemFrag_disjoint (m : Memory) {d1 d2 : BitVec 64 → Bool}
    (hdisj : ∀ a, !(d1 a && d2 a) = true) :
    rwMemFrag (fun a => d1 a || d2 a) m = rwMemFrag d1 m • rwMemFrag d2 m := by
  apply AtomSep.MachineFragCore.ext <;> try rfl
  · funext a
    change (if d1 a || d2 a then (some (.inr (.own 1, Iris.toAgree ⟨m.read8 a⟩)) : Option AtomSep.DataCellUR) else none) =
      (if d1 a then (some (.inr (.own 1, Iris.toAgree ⟨m.read8 a⟩)) : Option AtomSep.DataCellUR) else none) •
      (if d2 a then (some (.inr (.own 1, Iris.toAgree ⟨m.read8 a⟩)) : Option AtomSep.DataCellUR) else none)
    have hd := hdisj a
    cases h1 : d1 a <;> cases h2 : d2 a
    · rfl
    · rfl
    · simp only [Bool.true_or, ↓reduceIte, Bool.false_eq_true]; rfl
    · rw [h1, h2] at hd; cases hd

private theorem rwMemFrag_eq_fragPtsTo {addr : BitVec 64} {bs : List (BitVec 8)} {m : Memory}
    (hlen : bs.length ≤ 2 ^ 64)
    (hread : ∀ (i : Nat) (hi : i < bs.length), m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    rwMemFrag (addrRangeDom addr bs.length) m = fragPtsTo addr (.own 1) bs := by
  apply AtomSep.MachineFragCore.ext <;> try rfl
  · funext a
    change (if decide ((a - addr).toNat < bs.length) then _ else none) =
      (fragPtsTo addr (.own 1) bs).dataMem a
    simp only [fragPtsTo, hlen, ↓reduceIte]
    by_cases h : (a - addr).toNat < bs.length
    · simp only [h, decide_true, ↓reduceIte, ↓reduceDIte]
      have ha_eq : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
        have : BitVec.ofNat 64 (a - addr).toNat = a - addr := by
          rw [BitVec.ofNat_toNat]; exact BitVec.setWidth_eq (a - addr)
        rw [this]; bv_omega
      have hr := hread (a - addr).toNat h
      rw [ha_eq] at hr
      rw [hr]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]

private theorem readBytes_len_eq (m : Memory) (addr : BitVec 64) (len : Nat) :
    (m.readBytes addr len).length = len := by
  induction len generalizing addr with
  | zero => rfl
  | succ k ih => simp [Mem.readBytes, ih]

private theorem readBytes_getElem (m : Memory) (addr : BitVec 64) (len : Nat) (i : Nat) (hi : i < len) :
    (m.readBytes addr len)[i]'(by rw [readBytes_len_eq]; exact hi) =
      m.read8 (addr + BitVec.ofNat 64 i) := by
  induction len generalizing addr i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [Mem.readBytes]
    | succ j =>
      simp only [Mem.readBytes, List.getElem_cons_succ]
      have h := ih (addr + 1#64) j (by omega)
      have ha : addr + 1#64 + BitVec.ofNat 64 j = addr + BitVec.ofNat 64 (j + 1) := by bv_omega
      rwa [ha] at h

/-- Materialize an uninitialized writable range `mtPtsToUninit addr len` into initialized
    `mtPtsToBytes addr (.own 1) (ms.shared.mem.readBytes addr len)` against `ownMtStateAuth ms`. -/
theorem ownMtStateAuth_mtPtsToUninit_to_bytes {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {addr : BitVec 64} {len : Nat}
    (hts : ms.threads tid = some ts)
    (hva : UserVaMapped ms.shared.mem)
    (hsig : MtSigStateInv ms)
    (hlen : len ≤ 2 ^ 64) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ mtPtsToUninit addr len) ⊢
      iprop(|==> (ownMtStateAuth ms ∗ mtPtsToBytes addr (.own 1) (ms.shared.mem.readBytes addr len))) := by
  rw [mtPtsToUninit_eq_atTid tid, mtPtsToBytes_eq_atTid tid]
  refine ownMtStateAuth_frag_update hva hsig (fun ff _ _ hmr => ?_)
    (fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
    (fun ff hd => by
      intro t hne
      have hne' : ((atTid tid (fragPtsToUninit addr len) • ff).threads t).dit ≠ none := by
        simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_dit,
          fragPtsTo, AtomSep.fragPtsToCore, fragPtsToUninit, AtomSep.fragPtsToUninitCore] using hne
      obtain ⟨ts', hts', hd'⟩ := hd t hne'
      exact ⟨ts', hts', by
        simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_dit,
          fragPtsTo, AtomSep.fragPtsToCore, fragPtsToUninit, AtomSep.fragPtsToUninitCore] using hd'⟩)
    (fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr trivial)
    (hfpcr' := id) (hmov' := id)
    (hhw' := fun ff _ hhw =>
      mtHwMonRel_conc_preserved_swap
        (f := atTid tid (fragPtsToUninit addr len))
        (f' := atTid tid (fragPtsTo addr (.own 1) (ms.shared.mem.readBytes addr len)))
        (haddr := fun t => by simp [atTid, toThreadCpu, fragPtsTo, fragPtsToUninit])
        (hconc := fun t => by simp [atTid, toThreadCpu, fragPtsTo, fragPtsToUninit])
        (hzf := rfl) (hcf := rfl) (hz := rfl) (hc := rfl)
        (hmon := exclMonPreservedOrCleared_refl ms) hhw)
  have hts_mr := (mtMachineRelProp_threadSingle_iff hts _).mp hmr
  refine (mtMachineRelProp_threadSingle_iff hts _).mpr ?_
  have hcpu_eq : ∀ t, ((atTid tid (fragPtsTo addr (.own 1) (ms.shared.mem.readBytes addr len)) • ff).threads t) =
      ((atTid tid (fragPtsToUninit addr len) • ff).threads t) := fun t => by
    have h1 : toThreadCpu (fragPtsTo addr (.own 1) (ms.shared.mem.readBytes addr len)) = {} := rfl
    have h2 : toThreadCpu (fragPtsToUninit addr len) = {} := rfl
    simp [MtMachineFrag.op_threads, atTid, h1, h2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hts_mr.1
  · rw [projectTid_op, projectTid_atTid]
    have hs := hts_mr.2.1
    rw [projectTid_op, projectTid_atTid] at hs
    rcases hs with ⟨h1, h2, hdata, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
    refine ⟨h1, h2, ?_, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
    intro a c hc
    change (fragPtsTo addr (.own 1) (ms.shared.mem.readBytes addr len)).dataMem a • (projectTid tid ff).dataMem a = some c at hc
    have hlen_rb : (ms.shared.mem.readBytes addr len).length = len := readBytes_len_eq _ _ _
    simp only [fragPtsTo, hlen_rb, hlen, ↓reduceIte] at hc
    by_cases hidx : (a - addr).toNat < len
    · simp only [hidx, ↓reduceDIte] at hc
      have hbf_none : (projectTid tid ff).dataMem a = none := by
        cases hl : (projectTid tid ff).dataMem a with
        | none => rfl
        | some cl =>
          have hpre := hdata a ((Iris.Csum.inl (.excl ⟨.uninit⟩) : AtomSep.DataCellUR) • cl) (by
            change (fragPtsToUninit addr len).dataMem a • (projectTid tid ff).dataMem a = _
            simp only [fragPtsToUninit, hlen, hidx, ↓reduceIte, hl]; rfl)
          cases cl <;> exact False.elim hpre
      have hpre := hdata a (Iris.Csum.inl (.excl ⟨.uninit⟩)) (by
        change (fragPtsToUninit addr len).dataMem a • (projectTid tid ff).dataMem a = _
        simp only [fragPtsToUninit, hlen, hidx, ↓reduceIte, hbf_none]; rfl)
      rw [hbf_none] at hc
      cases hc
      have hread := readBytes_getElem ms.shared.mem addr len (a - addr).toNat hidx
      have ha_eq : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
        have : BitVec.ofNat 64 (a - addr).toNat = a - addr := by
          rw [BitVec.ofNat_toNat]; exact BitVec.setWidth_eq (a - addr)
        rw [this]; bv_omega
      rw [ha_eq] at hread
      refine ⟨DFrac.valid_own.mpr (by decide : (1 : Qp).val ≤ 1), ms.shared.mem.read8 a, ?_, hpre.2, rfl, hpre.1⟩
      congr 1
      exact congrArg DiscreteVal.mk hread
    · simp only [hidx, ↓reduceDIte] at hc
      exact hdata a c (by
        change (fragPtsToUninit addr len).dataMem a • (projectTid tid ff).dataMem a = some c
        simp only [fragPtsToUninit, hlen, hidx, ↓reduceIte]
        exact hc)
  · intro t ht hne
    rw [hcpu_eq t] at hne ⊢
    exact hts_mr.2.2.1 t ht hne
  · rw [hcpu_eq tid]; exact hts_mr.2.2.2.1
  · rw [hcpu_eq tid]; exact hts_mr.2.2.2.2.1
  · have hhw := hts_mr.2.2.2.2.2.1
    rw [projectTid_op, projectTid_atTid] at hhw ⊢
    exact hhw
  · rw [hcpu_eq tid]; exact hts_mr.2.2.2.2.2.2

/-- Forget concrete bytes of exclusive `mtPtsToBytes addr (.own 1) bs` back to `mtPtsToUninit addr bs.length`. -/
theorem ownMtStateAuth_mtPtsToBytes_to_uninit {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hts : ms.threads tid = some ts)
    (hva : UserVaMapped ms.shared.mem)
    (hsig : MtSigStateInv ms)
    (hlen : bs.length ≤ 2 ^ 64) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ mtPtsToBytes addr (.own 1) bs) ⊢
      iprop(|==> (ownMtStateAuth ms ∗ mtPtsToUninit addr bs.length)) := by
  rw [mtPtsToBytes_eq_atTid tid, mtPtsToUninit_eq_atTid tid]
  refine ownMtStateAuth_frag_update hva hsig (fun ff _ _ hmr => ?_)
    (fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
    (fun ff hd => by
      intro t hne
      have hne' : ((atTid tid (fragPtsTo addr (.own 1) bs) • ff).threads t).dit ≠ none := by
        simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_dit,
          fragPtsTo, AtomSep.fragPtsToCore, fragPtsToUninit, AtomSep.fragPtsToUninitCore] using hne
      obtain ⟨ts', hts', hd'⟩ := hd t hne'
      exact ⟨ts', hts', by
        simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_dit,
          fragPtsTo, AtomSep.fragPtsToCore, fragPtsToUninit, AtomSep.fragPtsToUninitCore] using hd'⟩)
    (fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr trivial)
    (hfpcr' := id) (hmov' := id)
    (hhw' := fun ff _ hhw =>
      mtHwMonRel_conc_preserved_swap
        (f := atTid tid (fragPtsTo addr (.own 1) bs))
        (f' := atTid tid (fragPtsToUninit addr bs.length))
        (haddr := fun t => by simp [atTid, toThreadCpu, fragPtsTo, fragPtsToUninit])
        (hconc := fun t => by simp [atTid, toThreadCpu, fragPtsTo, fragPtsToUninit])
        (hzf := rfl) (hcf := rfl) (hz := rfl) (hc := rfl)
        (hmon := exclMonPreservedOrCleared_refl ms) hhw)
  have hts_mr := (mtMachineRelProp_threadSingle_iff hts _).mp hmr
  refine (mtMachineRelProp_threadSingle_iff hts _).mpr ?_
  have hcpu_eq : ∀ t, ((atTid tid (fragPtsToUninit addr bs.length) • ff).threads t) =
      ((atTid tid (fragPtsTo addr (.own 1) bs) • ff).threads t) := fun t => by
    have h1 : toThreadCpu (fragPtsToUninit addr bs.length) = {} := rfl
    have h2 : toThreadCpu (fragPtsTo addr (.own 1) bs) = {} := rfl
    simp [MtMachineFrag.op_threads, atTid, h1, h2]
  refine ⟨hts_mr.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [projectTid_op, projectTid_atTid]
    have hs := hts_mr.2.1
    rw [projectTid_op, projectTid_atTid] at hs
    exact ProofLib.Arm64.Concurrent.Lib.ptsTo_to_uninit_rel hlen hs
  · intro t ht hne
    rw [hcpu_eq t] at hne ⊢
    exact hts_mr.2.2.1 t ht hne
  · rw [hcpu_eq tid]; exact hts_mr.2.2.2.1
  · rw [hcpu_eq tid]; exact hts_mr.2.2.2.2.1
  · have hhw := hts_mr.2.2.2.2.2.1
    rw [projectTid_op, projectTid_atTid] at hhw ⊢
    exact hhw
  · rw [hcpu_eq tid]; exact hts_mr.2.2.2.2.2.2

/-- Construct the minimal isolated memory agreeing with `m_real` on `rwDom` (as `Perm.rw`)
    and `roDom \ rwDom` (as `Perm.rx` on `codeDom`, `Perm.ro` elsewhere), unmapped outside. -/
private def minimalMem (rwDom roDom codeDom : BitVec 64 → Bool) (m_real : Memory) : Memory where
  cells := fun a =>
    if rwDom a then
      some (some (Perm.rw, { anon := false, lazyFree := false }), m_real.read8 a)
    else if roDom a then
      if codeDom a then
        some (some (Perm.rx, { anon := false, lazyFree := false }), m_real.read8 a)
      else
        some (some (Perm.ro, { anon := false, lazyFree := false }), m_real.read8 a)
    else
      none

private theorem minimalMem_userVaMapped {rwDom roDom codeDom : BitVec 64 → Bool} {m_real : Memory}
    (hva : UserVaMapped m_real)
    (hmapped : ∀ a, (rwDom a = true ∨ roDom a = true) → (m_real.perm a).mapped = true) :
    UserVaMapped (minimalMem rwDom roDom codeDom m_real) := by
  intro a hm
  unfold minimalMem Mem.perm at hm
  by_cases h1 : rwDom a = true
  · exact hva a (hmapped a (Or.inl h1))
  · by_cases h2 : roDom a = true
    · exact hva a (hmapped a (Or.inr h2))
    · simp [h1, h2] at hm

private theorem minimalMem_rw {rwDom roDom codeDom : BitVec 64 → Bool} {m_real : Memory}
    {a : BitVec 64} (ha : rwDom a = true) :
    (minimalMem rwDom roDom codeDom m_real).perm a = some Perm.rw ∧
    (minimalMem rwDom roDom codeDom m_real).isLazyFree a = false ∧
    (minimalMem rwDom roDom codeDom m_real).read8 a = m_real.read8 a := by
  simp [minimalMem, Mem.perm, Mem.isLazyFree, Mem.read8, ha]

private theorem minimalMem_ro {rwDom roDom codeDom : BitVec 64 → Bool} {m_real : Memory}
    {a : BitVec 64} (hnrw : rwDom a = false) (hro : roDom a = true) :
    (minimalMem rwDom roDom codeDom m_real).perm a = (if codeDom a then some Perm.rx else some Perm.ro) ∧
    (minimalMem rwDom roDom codeDom m_real).isLazyFree a = false ∧
    (minimalMem rwDom roDom codeDom m_real).read8 a = m_real.read8 a := by
  cases hc : codeDom a <;> simp [minimalMem, Mem.perm, Mem.isLazyFree, Mem.read8, hnrw, hro, hc]

private theorem minimalMem_out {rwDom roDom codeDom : BitVec 64 → Bool} {m_real : Memory}
    {a : BitVec 64} (hnrw : rwDom a = false) (hnro : roDom a = false) :
    (minimalMem rwDom roDom codeDom m_real).cells a = none := by
  simp [minimalMem, hnrw, hnro]

private theorem minimalMem_fetch_pure {rwDom roDom codeDom : BitVec 64 → Bool} {m_real : Memory}
    (hpure : CodeIsPureSeq m_real codeDom)
    (hcode_rx : ∀ a, codeDom a = true → m_real.perm a = some Perm.rx) :
    ∀ pc inst, Program.pureMem.fetchMem (minimalMem rwDom roDom codeDom m_real) pc = some inst →
      isPureSeqInstr inst = true := by
  intro pc inst hf
  unfold CpuProgram.fetchMem at hf
  by_cases hpc4 : pc.toNat % 4 ≠ 0
  · simp [hpc4] at hf
  · simp only [hpc4, ↓reduceIte] at hf
    by_cases hex : (!(minimalMem rwDom roDom codeDom m_real).canExec pc 4) = true
    · simp [hex] at hf
    · simp only [hex, Bool.false_eq_true, ↓reduceIte] at hf
      have hce : (minimalMem rwDom roDom codeDom m_real).canExec pc 4 = true := by
        cases h : (minimalMem rwDom roDom codeDom m_real).canExec pc 4 <;> simp_all
      have hx_byte : ∀ a, ((minimalMem rwDom roDom codeDom m_real).perm a).x = true →
          codeDom a = true ∧ (minimalMem rwDom roDom codeDom m_real).read8 a = m_real.read8 a := by
        intro a hx
        cases h1 : rwDom a with
        | true =>
          have hp := (minimalMem_rw (roDom := roDom) (codeDom := codeDom) (m_real := m_real) h1).1
          rw [hp] at hx; cases hx
        | false =>
          cases h2 : roDom a with
          | false =>
            have hc := minimalMem_out (codeDom := codeDom) (m_real := m_real) h1 h2
            have hp : (minimalMem rwDom roDom codeDom m_real).perm a = none := by unfold Mem.perm; rw [hc]
            rw [hp] at hx; cases hx
          | true =>
            obtain ⟨hp, _, hr8⟩ := minimalMem_ro (codeDom := codeDom) (m_real := m_real) h1 h2
            cases h3 : codeDom a with
            | true => exact ⟨rfl, hr8⟩
            | false => rw [hp, h3] at hx; cases hx
      simp only [Mem.canExec, Mem.allPerm, Bool.and_eq_true] at hce
      obtain ⟨hc0, hr0⟩ := hx_byte pc hce.1
      obtain ⟨hc1, hr1⟩ := hx_byte (pc + 1#64) hce.2.1
      obtain ⟨hc2, hr2⟩ := hx_byte (pc + 1#64 + 1#64) hce.2.2.1
      obtain ⟨hc3, hr3⟩ := hx_byte (pc + 1#64 + 1#64 + 1#64) hce.2.2.2.1
      have hce_real : m_real.canExec pc 4 = true := by
        simp only [Mem.canExec, Mem.allPerm, Bool.and_eq_true]
        refine ⟨by rw [hcode_rx _ hc0]; rfl, by rw [hcode_rx _ hc1]; rfl,
          by rw [hcode_rx _ hc2]; rfl, by rw [hcode_rx _ hc3]; rfl, trivial⟩
      have hr32 : (minimalMem rwDom roDom codeDom m_real).read32 pc = m_real.read32 pc := by
        unfold Mem.read32
        have e0 : pc + 0#64 = pc := by bv_omega
        have e2 : pc + 2#64 = pc + 1#64 + 1#64 := by bv_omega
        have e3 : pc + 3#64 = pc + 1#64 + 1#64 + 1#64 := by bv_omega
        rw [e0, e2, e3, hr0, hr1, hr2, hr3]
      rw [hr32] at hf
      have hf_real : Program.pureMem.fetchMem m_real pc = some inst := by
        unfold CpuProgram.fetchMem
        simp only [hpc4, ↓reduceIte, hce_real, Bool.not_true, Bool.false_eq_true]
        exact hf
      exact hpure pc inst hc0 hf_real

private theorem wpModeStop_unfold {Extra : Nat → Iris.GFunctor} {m : WpMode}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    wpModeStop (Extra := Extra) m prog stop tid E pc ⊢
      wpPreModeStop m prog stop (wpModeStop m prog stop) tid E pc := by
  cases m with
  | tot => simp only [wpModeStop_tot]; exact twpStop_unfold
  | div => simp only [wpModeStop_div]; exact entails_of_eq_u (wpStop_unfold prog stop tid E pc)

/-- Zero-step state-inspection rule for `wpModeStop m`: lets a proof inspect the current running
    `(ms, ts)` and perform any frame-preserving `bupd` against `ownMtStateAuth ms` without
    consuming a machine step. -/
private theorem wpModeStop_peek_state {Extra : Nat → Iris.GFunctor} {m : WpMode}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {P : MtIPropFor Extra}
    (h : ∀ (ms : GhostMtState) (ts : ThreadState),
      MtStateWfU ms → ms.shared.groupExit = none →
      ms.threads tid = some ts → ts.status = .Running → ts.pc = pc → ts.futexWait = none →
      iprop(P ∗ ownMtStateAuth ms) ⊢
        iprop(|==> (ownMtStateAuth ms ∗ wpModeStop m prog stop tid E pc))) :
    P ⊢ wpModeStop (Extra := Extra) m prog stop tid E pc := by
  refine Iris.BI.Entails.trans (Q := wpOneStepModeStop m prog stop (wpModeStop m prog stop) tid E pc
    (threadContOf m (wpModeStop m prog stop) tid E)) ?_ (wpModeStop_fold (m := m))
  rw [wpOneStepModeStop_eq]
  refine forall_intro fun ms => forall_intro fun tr => wand_intro (wand_intro ?_)
  -- Extract `MtStateWfU ms` and `ownMtStateAuth ms` from `MtStateInterpStop`.
  have hwf_ext :
      Iris.BI.Entails
        iprop((P ∗ MtStateInterpStop (Extra := Extra) prog stop ms tr) ∗
              ⌜∀ ts, ms.threads tid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none⌝)
        iprop(⌜MtStateWfU ms ∧
               ∀ ts, ms.threads tid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none⌝) := by
    rw [mtStateInterpStop_eq]
    refine (sep_mono sep_elim_right .rfl).trans ?_
    refine (sep_mono (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))) .rfl).trans ?_
    exact sep_and.trans (pure_elim_left fun hwf => pure_elim' fun hpc => pure_intro ⟨hwf, hpc⟩)
  refine pure_elim_keep_u hwf_ext fun ⟨hwf, hpc_all⟩ => ?_
  have htriv_done :
      ∀ (hd : ThreadCanStepOrDoneU prog ms tid)
        (hno : ∀ os ms'_raw, liveOsTid ms tid = some os → ¬ MtStep prog ms.ms os ms'_raw),
      Iris.BI.Entails
        iprop((P ∗ MtStateInterpStop (Extra := Extra) prog stop ms tr) ∗
              ⌜∀ ts, ms.threads tid = some ts → ts.status = .Running → ts.pc = pc ∧ ts.futexWait = none⌝)
        (AtomSep.MtIris.fupd E ∅ iprop(⌜stop ms.ms tr⌝ ∨
          (⌜ThreadCanStepOrDoneU prog ms tid⌝ ∗
           ∀ (os : Tid) (ms'_raw : MtState), ⌜liveOsTid ms tid = some os ∧ MtStep prog ms.ms os ms'_raw⌝ -∗
             laterMode m iprop(lcMode m -∗
               AtomSep.MtIris.fupd ∅ E iprop(∃ ms' : GhostMtState,
                 ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ ∗
                 MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
                 threadContOf m (wpModeStop m prog stop) tid E (threadNextU ms' tid) ∗
                 wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
                 (if ms'.nextTid > ms.nextTid then threadContU m (wpModeStop m prog stop) ms' ms.nextTid ⊤ else iprop(emp))))))) := by
    intro hd hno
    have hsub : (∅ : CoPset) ⊆ E := Iris.Std.LawfulSet.empty_subset
    refine (emp_sep.mpr.trans (sep_mono (AtomSep.MtIris.fupd_mask_subseteq (E1 := E) (E2 := ∅) hsub) .rfl)).trans ?_
    refine AtomSep.MtIris.fupd_frame_r.trans (Iris.fupd_mono ?_)
    refine sep_elim_right.trans (Entails.trans ?_ or_intro_r)
    refine emp_sep.mpr.trans (sep_mono (pure_intro hd) ?_)
    refine forall_intro fun os => forall_intro fun ms'_raw => wand_intro ?_
    exact sep_comm.mp.trans (sep_pure_elim_l_u fun ⟨hlive, hmt⟩ => False.elim (hno os ms'_raw hlive hmt))
  cases hge : ms.shared.groupExit with
  | some st =>
    exact htriv_done (by rw [threadCanStepOrDoneU_eq]; exact Or.inl (by simp [hge]))
      fun os ms'_raw _ hmt => by cases hmt <;> simp_all [GhostMtState.shared]
  | none =>
    cases hts : ms.threads tid with
    | none =>
      rw [← hts]
      exact htriv_done (by rw [threadCanStepOrDoneU_eq]; exact Or.inr (Or.inl (by simp [hts])))
        fun os ms'_raw hlive _ => by rw [liveOsTid_none_of_threads_none hts] at hlive; cases hlive
    | some ts =>
      by_cases hrun : ts.status = .Running
      · obtain ⟨hts_pc, haw⟩ := hpc_all ts hts hrun
        -- Pull `ownMtStateAuth ms` out of `MtStateInterpStop`, apply `h`, re-pack `MtStateInterpStop`,
        -- and unfold `wpModeStop m` at `(ms, tr)`.
        let Rest : MtIPropFor Extra :=
          iprop(ownSpawnAuth (mtIsMultiThreaded ms) ∗
                (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
                ⌜MtStateWfU ms⌝ ∗
                ⌜ms.procStatus = .Running ∨ stop ms.ms tr⌝ ∗
                (if ms.shared.groupExit.isNone then blockedRegsPoolU ms (ms.nextTid - 1) else emp) ∗
                (if ms.shared.groupExit.isNone then ownExclMonAuth ms else emp))
        have hsi_split : MtStateInterpStop (Extra := Extra) prog stop ms tr =
            iprop(ownMtStateAuth ms ∗ Rest) := mtStateInterpStop_eq prog stop ms tr
        have hstep1 :
            Iris.BI.Entails
              iprop((P ∗ MtStateInterpStop (Extra := Extra) prog stop ms tr) ∗
                    ⌜∀ ts1, some ts = some ts1 → ts1.status = .Running → ts1.pc = pc ∧ ts1.futexWait = none⌝)
              iprop(|==> (wpModeStop m prog stop tid E pc ∗ MtStateInterpStop prog stop ms tr ∗
                          ⌜∀ ts1, ms.threads tid = some ts1 → ts1.status = .Running → ts1.pc = pc ∧ ts1.futexWait = none⌝)) := by
          rw [hsi_split, hts]
          have hre1 :
              Iris.BI.Entails
                iprop((P ∗ ownMtStateAuth (Extra := Extra) ms ∗ Rest) ∗
                      ⌜∀ ts1, some ts = some ts1 → ts1.status = .Running → ts1.pc = pc ∧ ts1.futexWait = none⌝)
                iprop((P ∗ ownMtStateAuth ms) ∗ Rest ∗
                      ⌜∀ ts1, some ts = some ts1 → ts1.status = .Running → ts1.pc = pc ∧ ts1.futexWait = none⌝) :=
            entails_of_eq_u (by ac_rfl)
          refine hre1.trans ((sep_mono (h ms ts hwf hge hts hrun hts_pc haw) .rfl).trans (bupd_frame_right.trans (bupd_mono ?_)))
          exact entails_of_eq_u (by ac_rfl)
        refine (hstep1.trans (bupd_fupd (E := E))).trans (AtomSep.MtIris.fupd_elim (E1 := E) (E2 := E) (E3 := ∅) ?_)
        refine (sep_mono (wpModeStop_unfold (m := m)) .rfl).trans ?_
        rw [wpPreModeStop_eq, wpOneStepModeStop_eq]
        refine sep_assoc.mpr.trans ?_
        refine (sep_mono (wand_elim ((forall_elim ms).trans (forall_elim tr))) .rfl).trans ?_
        exact wand_elim .rfl
      · have hrun_f : ts.isRunnable = false := by
          unfold ThreadState.isRunnable
          cases hst : ts.status with
          | Running => exact absurd hst hrun
          | _ => rfl
        rw [← hts]
        exact htriv_done (by rw [threadCanStepOrDoneU_eq]; exact Or.inr (Or.inl (by simp [hts, hrun_f])))
          fun os ms'_raw hlive _ => by rw [liveOsTid_none_of_not_running hts hrun] at hlive; cases hlive

/-! ### Composable Read-Only/Code & Read-Write Ground Frames (`MtRoFrame`, `MtRwFrame`) -/

private theorem addr_add_sub_toNat (addr a : BitVec 64) :
    addr + BitVec.ofNat 64 (a - addr).toNat = a := by
  have : BitVec.ofNat 64 (a - addr).toNat = a - addr := by
    rw [BitVec.ofNat_toNat]; exact BitVec.setWidth_eq (a - addr)
  rw [this]; bv_omega

private theorem add_ofNat_sub_toNat (addr : BitVec 64) {len i : Nat}
    (hlen : len ≤ 2 ^ 64) (hi : i < len) :
    ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
  have : (addr + BitVec.ofNat 64 i) - addr = BitVec.ofNat 64 i := by bv_omega
  rw [this, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- A read-only/code bundle in `MtWorld` supporting arbitrary fractional (`DFrac.own q`) or
    discarded (`DFrac.discard`) byte ownership and executable code slices.
    - `frag` is held intact across the sequential call (returning every byte with its exact `DFrac`).
    - `roDom` covers all read-only data + code bytes; `codeDom ⊆ roDom` covers executable code bytes. -/
structure MtRoFrame where
  frag : MtMachineFrag
  roDom : BitVec 64 → Bool
  codeDom : BitVec 64 → Bool
  roMatches : Memory → Prop
  code_sub_ro : ∀ a, codeDom a = true → roDom a = true
  code_align4 : ∀ pc, pc.toNat % 4 = 0 → codeDom pc = true →
    ∀ i < 4, codeDom (pc + BitVec.ofNat 64 i) = true
  ro_agree : ∀ ms, MtMachineRelProp ms frag → ∀ a, roDom a = true →
    ms.shared.mem.isLazyFree a = false ∧
    (ms.shared.mem.perm a).r = true ∧
    (codeDom a = true → ms.shared.mem.perm a = some Perm.rx)
  code_icache : ∀ ms, MtMachineRelProp ms frag → ∀ a, codeDom a = true →
    ms.shared.icache a = .synced
  ro_bytes : ∀ ms, MtMachineRelProp ms frag → roMatches ms.shared.mem
  ro_bytes_eq : ∀ m1 m2, (∀ a, roDom a = true → m1.read8 a = m2.read8 a) →
    roMatches m1 → roMatches m2
  ro_read8_eq : ∀ ms1 ms2, MtMachineRelProp ms1 frag → MtMachineRelProp ms2 frag →
    ∀ a, roDom a = true → ms1.shared.mem.read8 a = ms2.shared.mem.read8 a
  code_pure : ∀ ms, MtMachineRelProp ms frag → CodeIsPureSeq ms.shared.mem codeDom
  disjoint_rw : ∀ ms tid rwDom m_min, MtMachineRelProp ms (atTid tid (rwMemFrag rwDom m_min) • frag) →
    ∀ a, roDom a = true → rwDom a = false

namespace MtRoFrame

/-- Empty read-only/code frame. -/
def empty : MtRoFrame where
  frag := {}
  roDom := fun _ => false
  codeDom := fun _ => false
  roMatches := fun _ => True
  code_sub_ro := fun _ h => by cases h
  code_align4 := fun _ _ h => by cases h
  ro_agree := fun _ _ _ h => by cases h
  code_icache := fun _ _ _ h => by cases h
  ro_bytes := fun _ _ => trivial
  ro_bytes_eq := fun _ _ _ h => h
  ro_read8_eq := fun _ _ _ _ _ h => by cases h
  code_pure := fun _ _ _ _ h _ => by cases h
  disjoint_rw := fun _ _ _ _ _ _ h => by cases h

/-- Read-only data buffer `mtPtsToBytes addr dq bs` with ANY fraction `dq : DFrac`
    (including shared fractional `.own (Qp.half 1)` or persistent `.discard`). -/
def ptsToBytes (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    MtRoFrame where
  frag := atTid mainTid (fragPtsTo addr dq bs)
  roDom := addrRangeDom addr bs.length
  codeDom := fun _ => false
  roMatches := fun m => ∀ (i : Nat) (hi : i < bs.length), m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi
  code_sub_ro := fun _ h => by cases h
  code_align4 := fun _ _ h => by cases h
  ro_agree := fun ms hrel a ha => by
    have hidx : (a - addr).toNat < bs.length := by simpa [addrRangeDom] using ha
    have hlin := hrel.2.2.1
    have hdc := hlin.1 a (.inr (dq, Iris.toAgree ⟨bs[(a - addr).toNat]'hidx⟩)) (by
      change (fragPtsTo addr dq bs).dataMem a = _
      simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte])
    rcases hdc with ⟨_, _, _, hnlf, _, hperm⟩
    refine ⟨hnlf, ?_, fun h => by cases h⟩
    cases dq with
    | discard => exact hperm
    | own _ | ownDiscard _ => change ms.shared.mem.perm a = some Perm.rw at hperm; rw [hperm]; rfl
  code_icache := fun _ _ _ h => by cases h
  ro_bytes := fun ms hrel i hi => by
    have hsub := add_ofNat_sub_toNat addr hlen hi
    have hdc := hrel.2.2.1.1 (addr + BitVec.ofNat 64 i) (.inr (dq, Iris.toAgree ⟨bs[i]'hi⟩)) (by
      change (fragPtsTo addr dq bs).dataMem (addr + BitVec.ofNat 64 i) = _
      simp only [fragPtsTo, hlen, ↓reduceIte, hsub, hi, ↓reduceDIte])
    rcases hdc with ⟨_, b, hag, _, hr8, _⟩
    have hb : bs[i]'hi = b := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag)
    exact hr8.trans hb.symm
  ro_bytes_eq := fun m1 m2 heq hm i hi => by
    have hdom : addrRangeDom addr bs.length (addr + BitVec.ofNat 64 i) = true := by
      simp [addrRangeDom, add_ofNat_sub_toNat addr hlen hi, hi]
    exact (heq _ hdom).symm.trans (hm i hi)
  ro_read8_eq := fun ms1 ms2 hr1 hr2 a ha => by
    have hidx : (a - addr).toNat < bs.length := by simpa [addrRangeDom] using ha
    have heq_a : addr + BitVec.ofNat 64 (a - addr).toNat = a := addr_add_sub_toNat addr a
    have get_b : ∀ ms, MtMachineRelProp ms (atTid mainTid (fragPtsTo addr dq bs)) →
        ms.shared.mem.read8 a = bs[(a - addr).toNat]'hidx := fun ms hr => by
      have hdc := hr.2.2.1.1 a (.inr (dq, Iris.toAgree ⟨bs[(a - addr).toNat]'hidx⟩)) (by
        change (fragPtsTo addr dq bs).dataMem a = _
        simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte])
      rcases hdc with ⟨_, b, hag, _, hr8, _⟩
      exact hr8.trans (congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag)).symm
    exact (get_b ms1 hr1).trans (get_b ms2 hr2).symm
  code_pure := fun _ _ _ _ h _ => by cases h
  disjoint_rw := fun ms tid rwDom m_min hrel a ha => by
    have hidx : (a - addr).toNat < bs.length := by simpa [addrRangeDom] using ha
    cases hrw : rwDom a with
    | false => rfl
    | true =>
      exfalso
      have hlin := hrel.2.2.1
      have hc_rw : (rwMemFrag rwDom m_min).dataMem a =
          some (Iris.Csum.inr (.own 1, Iris.toAgree ⟨m_min.read8 a⟩)) := by
        simp [rwMemFrag, rwMemLinuxFrag, AtomSep.ofLinuxCore, hrw]
      have hc_ro : (fragPtsTo addr dq bs).dataMem a =
          some (Iris.Csum.inr (dq, Iris.toAgree ⟨bs[(a - addr).toNat]'hidx⟩)) := by
        simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      have hcell := hlin.1 a _ (by
        change (rwMemFrag rwDom m_min).dataMem a • (fragPtsTo addr dq bs).dataMem a = _
        rw [hc_rw, hc_ro]; rfl)
      have := (dataCellRel_rw_own1_frame_none (c_bf := some _) rfl hcell).1
      cases this

/-- Executable pure-sequential code slice `mtCodeBytes addr slice`. -/
def codeBytes (addr : BitVec 64) (slice : List (BitVec 8))
    (halign : addr.toNat % 4 = 0)
    (hmod4 : slice.length % 4 = 0)
    (hlen : slice.length ≤ 2 ^ 64)
    (hpure : codeBytesIsPureSeq slice = true) : MtRoFrame where
  frag := atTid mainTid (fragCodeAt addr slice)
  roDom := addrRangeDom addr slice.length
  codeDom := addrRangeDom addr slice.length
  roMatches := fun m => ∀ (i : Nat) (hi : i < slice.length), m.read8 (addr + BitVec.ofNat 64 i) = slice[i]'hi
  code_sub_ro := fun _ h => h
  code_align4 := fun pc hpc4 h0 i hi => by
    simp only [addrRangeDom, decide_eq_true_eq] at h0 ⊢
    have hdiff_mod : (pc - addr).toNat % 4 = 0 := by
      have hsub := BitVec.toNat_sub pc addr
      have hp := pc.isLt; have ha := addr.isLt
      have hpow : (2 ^ 64 : Nat) % 4 = 0 := by decide
      omega
    have hadd : (pc + BitVec.ofNat 64 i - addr).toNat = (pc - addr).toNat + i := by
      have heq : pc + BitVec.ofNat 64 i - addr = (pc - addr) + BitVec.ofNat 64 i := by bv_omega
      rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hadd]
    omega
  ro_agree := fun ms hrel a ha => by
    have hidx : (a - addr).toNat < slice.length := by simpa [addrRangeDom] using ha
    have hcode := hrel.2.2.1.2.1 a (Iris.toAgree ⟨slice[(a - addr).toNat]'hidx⟩) (by
      change (fragCodeAt addr slice).codeMem a = _
      simp only [fragCodeAt, hlen, hidx, ↓reduceIte, ↓reduceDIte])
    rcases hcode with ⟨_, _, hrx, hnlf, _⟩
    exact ⟨hnlf, by rw [hrx]; rfl, fun _ => hrx⟩
  code_icache := fun ms hrel a ha => by
    have hidx : (a - addr).toNat < slice.length := by simpa [addrRangeDom] using ha
    exact icache_eq_synced_of_rank_ge_five
      (hrel.2.2.2.1.1 a (Iris.toAgree ⟨slice[(a - addr).toNat]'hidx⟩) (by
        change (fragCodeAt addr slice).codeMem a = _
        simp only [fragCodeAt, hlen, hidx, ↓reduceIte, ↓reduceDIte]))
  ro_bytes := fun ms hrel i hi => by
    have hsub := add_ofNat_sub_toNat addr hlen hi
    have hcode := hrel.2.2.1.2.1 (addr + BitVec.ofNat 64 i) (Iris.toAgree ⟨slice[i]'hi⟩) (by
      change (fragCodeAt addr slice).codeMem (addr + BitVec.ofNat 64 i) = _
      simp only [fragCodeAt, hlen, ↓reduceIte, hsub, hi, ↓reduceDIte])
    rcases hcode with ⟨b, hag, _, _, hr8⟩
    have hb : slice[i]'hi = b := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag)
    exact hr8.trans hb.symm
  ro_bytes_eq := fun m1 m2 heq hm i hi => by
    have hdom : addrRangeDom addr slice.length (addr + BitVec.ofNat 64 i) = true := by
      simp [addrRangeDom, add_ofNat_sub_toNat addr hlen hi, hi]
    exact (heq _ hdom).symm.trans (hm i hi)
  ro_read8_eq := fun ms1 ms2 hr1 hr2 a ha => by
    have hidx : (a - addr).toNat < slice.length := by simpa [addrRangeDom] using ha
    have get_b : ∀ ms, MtMachineRelProp ms (atTid mainTid (fragCodeAt addr slice)) →
        ms.shared.mem.read8 a = slice[(a - addr).toNat]'hidx := fun ms hr => by
      have hcode := hr.2.2.1.2.1 a (Iris.toAgree ⟨slice[(a - addr).toNat]'hidx⟩) (by
        change (fragCodeAt addr slice).codeMem a = _
        simp only [fragCodeAt, hlen, hidx, ↓reduceIte, ↓reduceDIte])
      rcases hcode with ⟨b, hag, _, _, hr8⟩
      exact hr8.trans (congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag)).symm
    exact (get_b ms1 hr1).trans (get_b ms2 hr2).symm
  code_pure := fun ms hrel => by
    refine codeIsPureSeq_of_codeBytes halign hmod4 hpure fun i hi => ?_
    have hsub := add_ofNat_sub_toNat addr hlen hi
    have hcode := hrel.2.2.1.2.1 (addr + BitVec.ofNat 64 i) (Iris.toAgree ⟨slice[i]'hi⟩) (by
      change (fragCodeAt addr slice).codeMem (addr + BitVec.ofNat 64 i) = _
      simp only [fragCodeAt, hlen, ↓reduceIte, hsub, hi, ↓reduceDIte])
    rcases hcode with ⟨b, hag, _, _, hr8⟩
    have hb : slice[i]'hi = b := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag)
    exact hr8.trans hb.symm
  disjoint_rw := fun ms tid rwDom m_min hrel a ha => by
    have hidx : (a - addr).toNat < slice.length := by simpa [addrRangeDom] using ha
    cases hrw : rwDom a with
    | false => rfl
    | true =>
      exfalso
      have hlin := hrel.2.2.1
      have hcode := hlin.2.1 a (Iris.toAgree ⟨slice[(a - addr).toNat]'hidx⟩) (by
        change (none : Option AtomSep.CodeCellUR) • (fragCodeAt addr slice).codeMem a = _
        simp only [fragCodeAt, hlen, hidx, ↓reduceIte, ↓reduceDIte]; rfl)
      rcases hcode with ⟨_, _, hrx, _, _⟩
      have hc_rw : (rwMemFrag rwDom m_min).dataMem a =
          some (Iris.Csum.inr (.own 1, Iris.toAgree ⟨m_min.read8 a⟩)) := by
        simp [rwMemFrag, rwMemLinuxFrag, AtomSep.ofLinuxCore, hrw]
      have hdata := hlin.1 a _ (by
        change (rwMemFrag rwDom m_min).dataMem a • (none : Option AtomSep.DataCellUR) = _
        rw [hc_rw]; rfl)
      have hpw : ms.shared.mem.perm a = some Perm.rw :=
        (dataCellRel_rw_own1_frame_none (c_bf := none) rfl hdata).2.1
      rw [hrx] at hpw; cases hpw

/-- Executable relocation-free compiled `CodeAtom` (`codeAtomIsPureSeq atom = true`,
    discharged via `by decide`, or `by decide +kernel` for larger 20+ insn atoms while staying
    strictly standard-axiom clean). -/
def codeAtom (atom : CodeAtom) (pl : LinkPlacement) (slice : List (BitVec 8))
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hpure : codeAtomIsPureSeq atom = true) : MtRoFrame :=
  let hp : atom.relocs = [] ∧ atom.bytes.length % 4 = 0 ∧
      (atom.align % 4 = 0 ∨ atom.align ≤ 4) ∧ codeBytesIsPureSeq atom.bytes = true := by
    unfold codeAtomIsPureSeq at hpure
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hpure
    exact ⟨List.isEmpty_iff.mp hpure.1.1.1, hpure.1.1.2, hpure.1.2, hpure.2⟩
  let hslice_eq : slice = atom.bytes := codeAtomRealizesSlice_eq_bytes_of_noRelocs hp.1 hreal
  let hr : (pl.atomAddr atom.id).toNat % Nat.max atom.align 4 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 48 := by
    unfold codeAtomRealizesSlice at hreal
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal
    exact ⟨hreal.1.1.1.2, hreal.1.1.2⟩
  let halign4 : (pl.atomAddr atom.id).toNat % 4 = 0 := by
    by_cases hge : 4 ≤ atom.align
    · have hmax : Nat.max atom.align 4 = atom.align := Nat.max_eq_left hge
      have hm := hr.1; rw [hmax] at hm
      rcases hp.2.2.1 with h4div | hle4
      · exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h4div)
          (Nat.dvd_of_mod_eq_zero hm))
      · have : atom.align = 4 := by omega
        rwa [this] at hm
    · have hmax : Nat.max atom.align 4 = 4 := Nat.max_eq_right (by omega)
      have hm := hr.1; rwa [hmax] at hm
  let hmod4 : slice.length % 4 = 0 := by rw [hslice_eq]; exact hp.2.1
  let hlen : slice.length ≤ 2 ^ 64 := by rw [hslice_eq]; have := hr.2; omega
  let hbytes_pure : codeBytesIsPureSeq slice = true := by rw [hslice_eq]; exact hp.2.2.2
  codeBytes (pl.atomAddr atom.id) slice halign4 hmod4 hlen hbytes_pure

/-- Combine two read-only/code frames (overlapping `roDom`s are allowed!). -/
def sep (r1 r2 : MtRoFrame) : MtRoFrame where
  frag := r1.frag • r2.frag
  roDom := fun a => r1.roDom a || r2.roDom a
  codeDom := fun a => r1.codeDom a || r2.codeDom a
  roMatches := fun m => r1.roMatches m ∧ r2.roMatches m
  code_sub_ro := fun a h => by
    simp only [Bool.or_eq_true] at h ⊢
    exact h.elim (fun h1 => Or.inl (r1.code_sub_ro a h1)) (fun h2 => Or.inr (r2.code_sub_ro a h2))
  code_align4 := fun pc hpc4 h0 i hi => by
    simp only [Bool.or_eq_true] at h0 ⊢
    exact h0.elim (fun h1 => Or.inl (r1.code_align4 pc hpc4 h1 i hi))
      (fun h2 => Or.inr (r2.code_align4 pc hpc4 h2 i hi))
  ro_agree := fun ms hrel a ha => by
    have hr1 := mtMachineRelProp_mono_left hrel
    have hr2 := mtMachineRelProp_mono_right hrel
    simp only [Bool.or_eq_true] at ha
    refine ⟨?_, ?_, fun hc => ?_⟩
    · rcases ha with h1 | h2
      · exact (r1.ro_agree ms hr1 a h1).1
      · exact (r2.ro_agree ms hr2 a h2).1
    · rcases ha with h1 | h2
      · exact (r1.ro_agree ms hr1 a h1).2.1
      · exact (r2.ro_agree ms hr2 a h2).2.1
    · simp only [Bool.or_eq_true] at hc
      rcases hc with c1 | c2
      · exact (r1.ro_agree ms hr1 a (r1.code_sub_ro a c1)).2.2 c1
      · exact (r2.ro_agree ms hr2 a (r2.code_sub_ro a c2)).2.2 c2
  code_icache := fun ms hrel a hc => by
    simp only [Bool.or_eq_true] at hc
    rcases hc with c1 | c2
    · exact r1.code_icache ms (mtMachineRelProp_mono_left hrel) a c1
    · exact r2.code_icache ms (mtMachineRelProp_mono_right hrel) a c2
  ro_bytes := fun ms hrel =>
    ⟨r1.ro_bytes ms (mtMachineRelProp_mono_left hrel),
     r2.ro_bytes ms (mtMachineRelProp_mono_right hrel)⟩
  ro_bytes_eq := fun m1 m2 heq ⟨hm1, hm2⟩ =>
    ⟨r1.ro_bytes_eq m1 m2 (fun a h => heq a (by simp [h])) hm1,
     r2.ro_bytes_eq m1 m2 (fun a h => heq a (by simp [h])) hm2⟩
  ro_read8_eq := fun ms1 ms2 hr1 hr2 a ha => by
    simp only [Bool.or_eq_true] at ha
    rcases ha with h1 | h2
    · exact r1.ro_read8_eq ms1 ms2 (mtMachineRelProp_mono_left hr1) (mtMachineRelProp_mono_left hr2) a h1
    · exact r2.ro_read8_eq ms1 ms2 (mtMachineRelProp_mono_right hr1) (mtMachineRelProp_mono_right hr2) a h2
  code_pure := fun ms hrel =>
    codeIsPureSeq_union (r1.code_pure ms (mtMachineRelProp_mono_left hrel))
      (r2.code_pure ms (mtMachineRelProp_mono_right hrel))
  disjoint_rw := fun ms tid rwDom m_min hrel a ha => by
    have hassoc1 : atTid tid (rwMemFrag rwDom m_min) • (r1.frag • r2.frag) =
        (atTid tid (rwMemFrag rwDom m_min) • r1.frag) • r2.frag :=
      ORA.assoc
    have hrel_l : MtMachineRelProp ms ((atTid tid (rwMemFrag rwDom m_min) • r1.frag) • r2.frag) := by
      rwa [hassoc1] at hrel
    have hrel1 : MtMachineRelProp ms (atTid tid (rwMemFrag rwDom m_min) • r1.frag) :=
      mtMachineRelProp_mono_left hrel_l
    have hrel2 : MtMachineRelProp ms (atTid tid (rwMemFrag rwDom m_min) • r2.frag) := by
      have hcomm : r1.frag • r2.frag = r2.frag • r1.frag := ORA.comm
      have hassoc2 : atTid tid (rwMemFrag rwDom m_min) • (r2.frag • r1.frag) =
          (atTid tid (rwMemFrag rwDom m_min) • r2.frag) • r1.frag :=
        ORA.assoc
      have hrel_r : MtMachineRelProp ms ((atTid tid (rwMemFrag rwDom m_min) • r2.frag) • r1.frag) := by
        rw [hcomm, hassoc2] at hrel; exact hrel
      exact mtMachineRelProp_mono_left hrel_r
    simp only [Bool.or_eq_true] at ha
    rcases ha with h1 | h2
    · exact r1.disjoint_rw ms tid rwDom m_min hrel1 a h1
    · exact r2.disjoint_rw ms tid rwDom m_min hrel2 a h2

/-- Minimal-memory agreement predicate for `MtRoFrame`, satisfied automatically by `minimalMem`. -/
@[expose] def MinMemOk (ro : MtRoFrame) (m : Memory) : Prop :=
  (∀ a, ro.roDom a = true →
    (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧
    (ro.codeDom a = true → m.perm a = some Perm.rx) ∧
    m.isLazyFree a = false) ∧
  ro.roMatches m

theorem MinMemOk.sep_left {r1 r2 : MtRoFrame} {m : Memory} (h : (r1.sep r2).MinMemOk m) :
    r1.MinMemOk m :=
  ⟨fun a ha => by
     obtain ⟨hpr, hrx, hlf⟩ := h.1 a (by simp [sep, ha])
     exact ⟨hpr, fun hc => hrx (by simp [sep, hc]), hlf⟩,
   h.2.1⟩

theorem MinMemOk.sep_right {r1 r2 : MtRoFrame} {m : Memory} (h : (r1.sep r2).MinMemOk m) :
    r2.MinMemOk m :=
  ⟨fun a ha => by
     obtain ⟨hpr, hrx, hlf⟩ := h.1 a (by simp [sep, ha])
     exact ⟨hpr, fun hc => hrx (by simp [sep, hc]), hlf⟩,
   h.2.2⟩

/-- 1-line `memPool` builder for `MtRoFrame.empty`. -/
theorem memPool_empty {m : Memory} (_ : MtRoFrame.empty.MinMemOk m) :
    memPool m MtRoFrame.empty.roDom ⊢ |==> AtomSep.emp := by
  rw [show MtRoFrame.empty.roDom = fun _ => false from rfl, AtomSep.memPool_false]
  exact AtomSep.bupd_intro _

/-- 1-line `memPool` builder extracting `CodeAtomLoaded atom pl` from `MtRoFrame.codeAtom`. -/
theorem memPool_codeAtom {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hpure : codeAtomIsPureSeq atom = true) {m : Memory}
    (hmin : (MtRoFrame.codeAtom atom pl slice hreal hpure).MinMemOk m) :
    memPool m (MtRoFrame.codeAtom atom pl slice hreal hpure).roDom ⊢ |==> CodeAtomLoaded atom pl := by
  have hlen : slice.length ≤ 2 ^ 64 := by
    have hno : atom.relocs = [] := by
      unfold codeAtomIsPureSeq at hpure
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hpure
      exact List.isEmpty_iff.mp hpure.1.1.1
    have hslice_eq := codeAtomRealizesSlice_eq_bytes_of_noRelocs hno hreal
    unfold codeAtomRealizesSlice at hreal
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal
    have hb := hreal.1.1.2
    rw [hslice_eq]; omega
  have hrx : ∀ (i : Nat) (hi : i < slice.length),
      m.perm (pl.atomAddr atom.id + BitVec.ofNat 64 i) = some Perm.rx ∧
      m.isLazyFree (pl.atomAddr atom.id + BitVec.ofNat 64 i) = false ∧
      m.read8 (pl.atomAddr atom.id + BitVec.ofNat 64 i) = slice[i]'hi := by
    intro i hi
    have hdom : addrRangeDom (pl.atomAddr atom.id) slice.length (pl.atomAddr atom.id + BitVec.ofNat 64 i) = true := by
      simp [addrRangeDom, add_ofNat_sub_toNat (pl.atomAddr atom.id) hlen hi, hi]
    obtain ⟨_, hperm_rx, hlf⟩ := hmin.1 _ hdom
    exact ⟨hperm_rx hdom, hlf, hmin.2 i hi⟩
  have hpool : memPool m (addrRangeDom (pl.atomAddr atom.id) slice.length) =
      (codeAt (pl.atomAddr atom.id) slice ∗ ptsTo (pl.atomAddr atom.id) .discarded slice) :=
    AtomSep.memPool_range_rx m (pl.atomAddr atom.id) slice hlen hrx
  change memPool m (addrRangeDom (pl.atomAddr atom.id) slice.length) ⊢ |==> CodeAtomLoaded atom pl
  rw [hpool]
  refine AtomSep.Entails.trans ?_ (AtomSep.bupd_intro _)
  refine AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
  unfold CodeAtomLoaded
  exact AtomSep.Entails.trans (AtomSep.pure_sepConj_intro_left hreal AtomSep.Entails.rfl)
    (AtomSep.sepExists_intro (fun s => ⌜codeAtomRealizesSlice atom pl s = true⌝ ∗ codeAt (pl.atomAddr atom.id) s) slice)

/-- 1-line `memPool` builder extracting `ptsTo addr .discarded bs` from `MtRoFrame.ptsToBytes`
    (regardless of the caller's original `DFrac` in `MtWorld`). -/
theorem memPool_ptsTo_discarded {addr : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)}
    {hlen : bs.length ≤ 2 ^ 64} {m : Memory}
    (hmin : (MtRoFrame.ptsToBytes addr dq bs hlen).MinMemOk m) :
    memPool m (MtRoFrame.ptsToBytes addr dq bs hlen).roDom ⊢ |==> ptsTo addr .discarded bs := by
  have hro : ∀ (i : Nat) (hi : i < bs.length),
      (m.perm (addr + BitVec.ofNat 64 i) = some Perm.ro ∨
       m.perm (addr + BitVec.ofNat 64 i) = some Perm.rx) ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
    intro i hi
    have hdom : addrRangeDom addr bs.length (addr + BitVec.ofNat 64 i) = true := by
      simp [addrRangeDom, add_ofNat_sub_toNat addr hlen hi, hi]
    obtain ⟨hpr, _, hlf⟩ := hmin.1 _ hdom
    exact ⟨hpr.symm, hlf, hmin.2 i hi⟩
  refine AtomSep.Entails.trans
    (AtomSep.ObjLink.memPool_range_ro_or_rx m addr bs hlen hro)
    (AtomSep.bupd_intro _)

/-- 1-line `memPool` builder combining two `MtRoFrame`s (even if their `roDom`s overlap!). -/
theorem memPool_sep {r1 r2 : MtRoFrame} {m : Memory} {P1 P2 : SepProp}
    (hmin : (r1.sep r2).MinMemOk m)
    (h1 : r1.MinMemOk m → memPool m r1.roDom ⊢ |==> P1)
    (h2 : r2.MinMemOk m → memPool m r2.roDom ⊢ |==> P2) :
    memPool m (r1.sep r2).roDom ⊢ |==> (P1 ∗ P2) := by
  have hdup := AtomSep.memPool_frozen_dup m (frozenDom := (r1.sep r2).roDom) fun a ha =>
    ⟨(hmin.1 a ha).1, (hmin.1 a ha).2.2⟩
  rw [hdup]
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono
      (AtomSep.Entails.trans (AtomSep.memPool_sub m fun a ha => by simp [sep, ha])
        (h1 hmin.sep_left))
      (AtomSep.Entails.trans (AtomSep.memPool_sub m fun a ha => by simp [sep, ha])
        (h2 hmin.sep_right)))
    (AtomSep.bupd_sepConj P1 P2)

end MtRoFrame

/-- Composable mutable read-write buffer & scratch-stack bundle in `MtWorld`.
    - `materialize` turns `preProp` into `ownMtFrag (atTid tid (rwMemFrag dom ms.shared.mem))`
      and automatically proves `domValid ∧ preMatches ms.shared.mem` (including pairwise
      disjointness across `sep` with zero manual disjointness proof from callers!).
    - `unpack` turns `ownMtFrag (atTid tid (rwMemFrag dom sf.mem))` back into `postProp sf.mem`
      (returning byte buffers with their updated bytes `sf.mem.readBytes addr len` and scratch
      stack/uninit ranges as `mtPtsToUninit addr len`). -/
structure MtRwFrame (Extra : Nat → Iris.GFunctor) where
  dom : BitVec 64 → Bool
  preProp : MtIPropFor Extra
  postProp : Memory → MtIPropFor Extra
  domValid : Prop
  preMatches : Memory → Prop
  preMatches_eq : ∀ m1 m2, (∀ a, dom a = true → m1.read8 a = m2.read8 a) →
    preMatches m1 → preMatches m2
  materialize : ∀ (ms : GhostMtState) (tid : Tid) (ts : ThreadState),
    ms.threads tid = some ts → UserVaMapped ms.shared.mem → MtSigStateInv ms →
    Iris.BI.Entails iprop(ownMtStateAuth (Extra := Extra) ms ∗ preProp)
      iprop(|==> (⌜domValid ∧ preMatches ms.shared.mem⌝ ∗
                  ownMtStateAuth ms ∗ ownMtFrag (atTid tid (rwMemFrag dom ms.shared.mem))))
  unpack : ∀ (ms : GhostMtState) (tid : Tid) (ts : ThreadState) (m_min : Memory),
    ms.threads tid = some ts → UserVaMapped ms.shared.mem → MtSigStateInv ms →
    domValid →
    Iris.BI.Entails iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (atTid tid (rwMemFrag dom m_min)))
      iprop(|==> (ownMtStateAuth ms ∗ postProp m_min))

namespace MtRwFrame

/-- Empty mutable read-write frame. -/
def empty {Extra : Nat → Iris.GFunctor} : MtRwFrame Extra where
  dom := fun _ => false
  preProp := iprop(emp)
  postProp := fun _ => iprop(emp)
  domValid := True
  preMatches := fun _ => True
  preMatches_eq := fun _ _ _ h => h
  materialize := fun ms tid _ _ _ _ => by
    rw [rwMemFrag_false, atTid_unit, ownMtFrag_unit]
    exact (emp_sep.mpr.trans (sep_mono (pure_intro ⟨trivial, trivial⟩) .rfl)).trans bupd_intro
  unpack := fun ms tid _ m_min _ _ _ _ => by
    rw [rwMemFrag_false, atTid_unit, ownMtFrag_unit]
    exact bupd_intro

/-- Mutable exclusive byte buffer `mtPtsToBytes addr (.own 1) bs`.
    Unpacks after the call to `mtPtsToBytes addr (.own 1) (sf.mem.readBytes addr bs.length)`. -/
def ptsToBytes {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    MtRwFrame Extra where
  dom := addrRangeDom addr bs.length
  preProp := mtPtsToBytes addr (.own 1) bs
  postProp := fun m => mtPtsToBytes addr (.own 1) (m.readBytes addr bs.length)
  domValid := True
  preMatches := fun m => ∀ (i : Nat) (hi : i < bs.length), m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi
  preMatches_eq := fun m1 m2 heq hm i hi => by
    have hdom : addrRangeDom addr bs.length (addr + BitVec.ofNat 64 i) = true := by
      simp [addrRangeDom, add_ofNat_sub_toNat addr hlen hi, hi]
    exact (heq _ hdom).symm.trans (hm i hi)
  materialize := fun ms tid ts hts _ _ => by
    rw [mtPtsToBytes_eq_atTid tid]
    have hread :
        Iris.BI.Entails
          iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (atTid tid (fragPtsTo addr (.own 1) bs)))
          iprop(⌜∀ (i : Nat) (hi : i < bs.length), ms.shared.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi⌝) := by
      refine (ownMtStateAuth_frag_agree ms _).trans (pure_elim' fun ⟨_, _, hrel⟩ => pure_intro fun i hi => ?_)
      have hsub := add_ofNat_sub_toNat addr hlen hi
      have hdc := hrel.2.2.1.1 (addr + BitVec.ofNat 64 i) (.inr (.own 1, Iris.toAgree ⟨bs[i]'hi⟩)) (by
        change (fragPtsTo addr (.own 1) bs).dataMem (addr + BitVec.ofNat 64 i) = _
        simp only [fragPtsTo, hlen, ↓reduceIte, hsub, hi, ↓reduceDIte])
      rcases hdc with ⟨_, b, hag, _, hr8, _⟩
      exact hr8.trans (congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag)).symm
    refine pure_elim_keep_u hread fun hm => ?_
    rw [rwMemFrag_eq_fragPtsTo hlen hm]
    exact (emp_sep.mpr.trans (sep_mono (pure_intro ⟨trivial, hm⟩) .rfl)).trans bupd_intro
  unpack := fun ms tid _ m_min _ _ _ _ => by
    have hlen_rb : (m_min.readBytes addr bs.length).length = bs.length := readBytes_len_eq _ _ _
    have hfrag : rwMemFrag (addrRangeDom addr bs.length) m_min =
        fragPtsTo addr (.own 1) (m_min.readBytes addr bs.length) := by
      have h := rwMemFrag_eq_fragPtsTo (addr := addr) (bs := m_min.readBytes addr bs.length) (m := m_min)
        (by rw [hlen_rb]; exact hlen)
        (fun i hi => (readBytes_getElem m_min addr bs.length i (by omega)).symm)
      simpa only [hlen_rb] using h
    rw [hfrag, ← mtPtsToBytes_eq_atTid tid]
    exact bupd_intro

/-- Uninitialized mutable writable byte slice `mtPtsToUninit addr len` (e.g. caller stack).
    Materializes against `ownMtStateAuth ms` and forgets back to `mtPtsToUninit addr len` on return. -/
def ptsToUninit {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
    MtRwFrame Extra where
  dom := addrRangeDom addr len
  preProp := mtPtsToUninit addr len
  postProp := fun _ => mtPtsToUninit addr len
  domValid := True
  preMatches := fun _ => True
  preMatches_eq := fun _ _ _ h => h
  materialize := fun ms tid ts hts hva hsig => by
    refine (ownMtStateAuth_mtPtsToUninit_to_bytes hts hva hsig hlen).trans (bupd_mono ?_)
    have hlen_rb : (ms.shared.mem.readBytes addr len).length = len := readBytes_len_eq _ _ _
    have hfrag : rwMemFrag (addrRangeDom addr len) ms.shared.mem =
        fragPtsTo addr (.own 1) (ms.shared.mem.readBytes addr len) := by
      have h := rwMemFrag_eq_fragPtsTo (addr := addr) (bs := ms.shared.mem.readBytes addr len) (m := ms.shared.mem)
        (by rw [hlen_rb]; exact hlen)
        (fun i hi => (readBytes_getElem ms.shared.mem addr len i (by omega)).symm)
      simpa only [hlen_rb] using h
    rw [mtPtsToBytes_eq_atTid tid, ← hfrag]
    exact emp_sep.mpr.trans (sep_mono (pure_intro ⟨trivial, trivial⟩) .rfl)
  unpack := fun ms tid ts m_min hts hva hsig _ => by
    have hlen_rb : (m_min.readBytes addr len).length = len := readBytes_len_eq _ _ _
    have hfrag : rwMemFrag (addrRangeDom addr len) m_min =
        fragPtsTo addr (.own 1) (m_min.readBytes addr len) := by
      have h := rwMemFrag_eq_fragPtsTo (addr := addr) (bs := m_min.readBytes addr len) (m := m_min)
        (by rw [hlen_rb]; exact hlen)
        (fun i hi => (readBytes_getElem m_min addr len i (by omega)).symm)
      simpa only [hlen_rb] using h
    rw [hfrag, ← mtPtsToBytes_eq_atTid tid]
    have hb := ownMtStateAuth_mtPtsToBytes_to_uninit (Extra := Extra) hts hva hsig
      (addr := addr) (bs := m_min.readBytes addr len) (by rw [hlen_rb]; exact hlen)
    simpa only [hlen_rb] using hb

/-- Combine two disjoint mutable read-write frames (disjointness is automatically extracted
    during `materialize` from exclusive `.own 1` separation in `MtWorld`!). -/
def sep {Extra : Nat → Iris.GFunctor} (r1 r2 : MtRwFrame Extra) : MtRwFrame Extra where
  dom := fun a => r1.dom a || r2.dom a
  preProp := iprop(r1.preProp ∗ r2.preProp)
  postProp := fun m => iprop(r1.postProp m ∗ r2.postProp m)
  domValid := r1.domValid ∧ r2.domValid ∧ (∀ a, !(r1.dom a && r2.dom a) = true)
  preMatches := fun m => r1.preMatches m ∧ r2.preMatches m
  preMatches_eq := fun m1 m2 heq ⟨hm1, hm2⟩ =>
    ⟨r1.preMatches_eq m1 m2 (fun a h => heq a (by simp [h])) hm1,
     r2.preMatches_eq m1 m2 (fun a h => heq a (by simp [h])) hm2⟩
  materialize := fun ms tid ts hts hva hsig => by
    have hre1 :
        Iris.BI.Entails
          iprop(ownMtStateAuth (Extra := Extra) ms ∗ (r1.preProp ∗ r2.preProp))
          iprop((ownMtStateAuth ms ∗ r1.preProp) ∗ r2.preProp) :=
      entails_of_eq_u (by ac_rfl)
    refine hre1.trans ((sep_mono (r1.materialize ms tid ts hts hva hsig) .rfl).trans (bupd_frame_right.trans ((bupd_mono ?_).trans bupd_trans)))
    refine sep_assoc.mp.trans (sep_pure_elim_l_u fun ⟨hv1, hm1⟩ => ?_)
    have hre2 :
        Iris.BI.Entails
          iprop((ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (atTid tid (rwMemFrag r1.dom ms.shared.mem))) ∗ r2.preProp)
          iprop((ownMtStateAuth ms ∗ r2.preProp) ∗ ownMtFrag (atTid tid (rwMemFrag r1.dom ms.shared.mem))) :=
      entails_of_eq_u (by ac_rfl)
    refine hre2.trans ((sep_mono (r2.materialize ms tid ts hts hva hsig) .rfl).trans (bupd_frame_right.trans ((bupd_mono ?_).trans bupd_trans)))
    refine sep_assoc.mp.trans (sep_pure_elim_l_u fun ⟨hv2, hm2⟩ => ?_)
    have hre3 :
        Iris.BI.Entails
          iprop((ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (atTid tid (rwMemFrag r2.dom ms.shared.mem))) ∗
                ownMtFrag (atTid tid (rwMemFrag r1.dom ms.shared.mem)))
          iprop(ownMtStateAuth ms ∗
                ownMtFrag (atTid tid (rwMemFrag r1.dom ms.shared.mem) • atTid tid (rwMemFrag r2.dom ms.shared.mem))) := by
      rw [ownMtFrag_op]; exact entails_of_eq_u (by ac_rfl)
    refine hre3.trans ?_
    have hdisj_ext :
        Iris.BI.Entails
          iprop(ownMtStateAuth (Extra := Extra) ms ∗
                ownMtFrag (atTid tid (rwMemFrag r1.dom ms.shared.mem) • atTid tid (rwMemFrag r2.dom ms.shared.mem)))
          iprop(⌜∀ a, !(r1.dom a && r2.dom a) = true⌝) := by
      refine (ownMtStateAuth_frag_agree ms _).trans (pure_elim' fun ⟨_, _, hrel⟩ => pure_intro fun a => ?_)
      cases h1 : r1.dom a <;> cases h2 : r2.dom a <;> try rfl
      exfalso
      have hc1 : (rwMemFrag r1.dom ms.shared.mem).dataMem a =
          some (Iris.Csum.inr (.own 1, Iris.toAgree ⟨ms.shared.mem.read8 a⟩)) := by
        simp [rwMemFrag, rwMemLinuxFrag, AtomSep.ofLinuxCore, h1]
      have hc2 : (rwMemFrag r2.dom ms.shared.mem).dataMem a =
          some (Iris.Csum.inr (.own 1, Iris.toAgree ⟨ms.shared.mem.read8 a⟩)) := by
        simp [rwMemFrag, rwMemLinuxFrag, AtomSep.ofLinuxCore, h2]
      have hcell := hrel.2.2.1.1 a _ (by
        change (rwMemFrag r1.dom ms.shared.mem).dataMem a • (rwMemFrag r2.dom ms.shared.mem).dataMem a = _
        rw [hc1, hc2]; rfl)
      have := (dataCellRel_rw_own1_frame_none (c_bf := some _) rfl hcell).1
      cases this
    refine pure_elim_keep_u hdisj_ext fun hdisj => ?_
    rw [← atTid_op, ← rwMemFrag_disjoint ms.shared.mem hdisj]
    exact (emp_sep.mpr.trans (sep_mono (pure_intro ⟨⟨hv1, hv2, hdisj⟩, ⟨hm1, hm2⟩⟩) .rfl)).trans bupd_intro
  unpack := fun ms tid ts m_min hts hva hsig ⟨hv1, hv2, hdisj⟩ => by
    rw [rwMemFrag_disjoint m_min hdisj, atTid_op, ownMtFrag_op]
    have hre1 :
        Iris.BI.Entails
          iprop(ownMtStateAuth (Extra := Extra) ms ∗
                (ownMtFrag (atTid tid (rwMemFrag r1.dom m_min)) ∗ ownMtFrag (atTid tid (rwMemFrag r2.dom m_min))))
          iprop((ownMtStateAuth ms ∗ ownMtFrag (atTid tid (rwMemFrag r1.dom m_min))) ∗
                ownMtFrag (atTid tid (rwMemFrag r2.dom m_min))) :=
      entails_of_eq_u (by ac_rfl)
    refine hre1.trans ((sep_mono (r1.unpack ms tid ts m_min hts hva hsig hv1) .rfl).trans (bupd_frame_right.trans ((bupd_mono ?_).trans bupd_trans)))
    have hre2 :
        Iris.BI.Entails
          iprop((ownMtStateAuth (Extra := Extra) ms ∗ r1.postProp m_min) ∗ ownMtFrag (atTid tid (rwMemFrag r2.dom m_min)))
          iprop((ownMtStateAuth ms ∗ ownMtFrag (atTid tid (rwMemFrag r2.dom m_min))) ∗ r1.postProp m_min) :=
      entails_of_eq_u (by ac_rfl)
    refine hre2.trans ((sep_mono (r2.unpack ms tid ts m_min hts hva hsig hv2) .rfl).trans (bupd_frame_right.trans (bupd_mono ?_)))
    exact entails_of_eq_u (by ac_rfl)

/-- Minimal-memory agreement predicate for `MtRwFrame`, satisfied automatically by `minimalMem`. -/
@[expose] def MinMemOk {Extra : Nat → Iris.GFunctor} (rw : MtRwFrame Extra) (m : Memory) : Prop :=
  (∀ a, rw.dom a = true → m.perm a = some Perm.rw ∧ m.isLazyFree a = false) ∧
  rw.domValid ∧ rw.preMatches m

theorem MinMemOk.sep_left {Extra : Nat → Iris.GFunctor} {r1 r2 : MtRwFrame Extra} {m : Memory}
    (h : (r1.sep r2).MinMemOk m) : r1.MinMemOk m := by
  unfold MinMemOk MtRwFrame.sep at h
  exact ⟨fun a ha => h.1 a (by simp [ha]), h.2.1.1, h.2.2.1⟩

theorem MinMemOk.sep_right {Extra : Nat → Iris.GFunctor} {r1 r2 : MtRwFrame Extra} {m : Memory}
    (h : (r1.sep r2).MinMemOk m) : r2.MinMemOk m := by
  unfold MinMemOk MtRwFrame.sep at h
  exact ⟨fun a ha => h.1 a (by simp [ha]), h.2.1.2.1, h.2.2.2⟩

/-- 1-line `memPool` builder for `MtRwFrame.empty`. -/
theorem memPool_empty {Extra : Nat → Iris.GFunctor} {m : Memory}
    (_ : (MtRwFrame.empty (Extra := Extra)).MinMemOk m) :
    memPool m (MtRwFrame.empty (Extra := Extra)).dom ⊢ |==> AtomSep.emp := by
  rw [show (MtRwFrame.empty (Extra := Extra)).dom = fun _ => false from rfl, AtomSep.memPool_false]
  exact AtomSep.bupd_intro _

/-- 1-line `memPool` builder extracting `ptsTo addr .full bs` from `MtRwFrame.ptsToBytes`. -/
theorem memPool_ptsTo_full {Extra : Nat → Iris.GFunctor}
    {addr : BitVec 64} {bs : List (BitVec 8)} {hlen : bs.length ≤ 2 ^ 64} {m : Memory}
    (hmin : (MtRwFrame.ptsToBytes (Extra := Extra) addr bs hlen).MinMemOk m) :
    memPool m (MtRwFrame.ptsToBytes (Extra := Extra) addr bs hlen).dom ⊢ |==> ptsTo addr .full bs := by
  have hrw : ∀ (i : Nat) (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
    intro i hi
    have hdom : addrRangeDom addr bs.length (addr + BitVec.ofNat 64 i) = true := by
      simp [addrRangeDom, add_ofNat_sub_toNat addr hlen hi, hi]
    obtain ⟨hp, hlf⟩ := hmin.1 _ hdom
    exact ⟨hp, hlf, hmin.2.2 i hi⟩
  change memPool m (addrRangeDom addr bs.length) ⊢ |==> ptsTo addr .full bs
  rw [AtomSep.memPool_range_rw m addr bs hlen hrw]
  exact AtomSep.bupd_intro _

/-- 1-line `memPool` builder extracting `ptsToUninit addr len` from `MtRwFrame.ptsToUninit`. -/
theorem memPool_ptsToUninit {Extra : Nat → Iris.GFunctor}
    {addr : BitVec 64} {len : Nat} {hlen : len ≤ 2 ^ 64} {m : Memory}
    (hmin : (MtRwFrame.ptsToUninit (Extra := Extra) addr len hlen).MinMemOk m) :
    AtomSep.Entails (memPool m (MtRwFrame.ptsToUninit (Extra := Extra) addr len hlen).dom)
      (AtomSep.bupd (AtomSep.ptsToUninit addr len)) := by
  have hlen_rb : (m.readBytes addr len).length = len := readBytes_len_eq _ _ _
  have hrw : ∀ (i : Nat) (hi : i < (m.readBytes addr len).length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = (m.readBytes addr len)[i]'hi := by
    intro i hi
    have hi' : i < len := by omega
    have hdom : addrRangeDom addr len (addr + BitVec.ofNat 64 i) = true := by
      simp [addrRangeDom, add_ofNat_sub_toNat addr hlen hi', hi']
    obtain ⟨hp, hlf⟩ := hmin.1 _ hdom
    exact ⟨hp, hlf, (readBytes_getElem m addr len i hi').symm⟩
  have hpool := AtomSep.memPool_range_rw m addr (m.readBytes addr len) (by rw [hlen_rb]; exact hlen) hrw
  change AtomSep.Entails (memPool m (addrRangeDom addr len)) (AtomSep.bupd (AtomSep.ptsToUninit addr len))
  rw [← hlen_rb, hpool]
  exact AtomSep.ptsTo_uninit_of_full addr (m.readBytes addr len)

/-- 1-line `memPool` builder extracting `StackBelow sp cap` from `MtRwFrame.ptsToUninit (sp - cap) cap`. -/
theorem memPool_stackBelow {Extra : Nat → Iris.GFunctor}
    {sp : BitVec 64} {cap : Nat} (hcap : cap ≤ sp.toNat) {m : Memory}
    (hmin : (MtRwFrame.ptsToUninit (Extra := Extra) (sp - BitVec.ofNat 64 cap) cap (by have := sp.isLt; omega)).MinMemOk m) :
    memPool m (MtRwFrame.ptsToUninit (Extra := Extra) (sp - BitVec.ofNat 64 cap) cap (by have := sp.isLt; omega)).dom ⊢
      |==> StackBelow sp cap := by
  refine AtomSep.Entails.trans (memPool_ptsToUninit hmin) (AtomSep.bupd_mono ?_)
  unfold StackBelow
  exact AtomSep.pure_sepConj_intro_left hcap AtomSep.Entails.rfl

/-- 1-line `memPool` builder splitting `MtRwFrame.sep r1 r2` using the auto-extracted disjointness in `MinMemOk`. -/
theorem memPool_sep {Extra : Nat → Iris.GFunctor} {r1 r2 : MtRwFrame Extra} {m : Memory}
    {P1 P2 : SepProp}
    (hmin : (r1.sep r2).MinMemOk m)
    (h1 : r1.MinMemOk m → memPool m r1.dom ⊢ |==> P1)
    (h2 : r2.MinMemOk m → memPool m r2.dom ⊢ |==> P2) :
    memPool m (r1.sep r2).dom ⊢ |==> (P1 ∗ P2) := by
  have hdisj : ∀ a, !(r1.dom a && r2.dom a) = true := by
    unfold MinMemOk MtRwFrame.sep at hmin
    exact hmin.2.1.2.2
  have hdom_eq : (r1.sep r2).dom = fun a => r1.dom a || r2.dom a := rfl
  rw [hdom_eq, AtomSep.memPool_disjoint m hdisj]
  exact AtomSep.Entails.trans
    (AtomSep.sepConj_mono (h1 hmin.sep_left) (h2 hmin.sep_right))
    (AtomSep.bupd_sepConj P1 P2)

end MtRwFrame

/-! ### Projection Simplifiers & `GroundHoldsAt` Byte-Read Helpers -/

@[simp] theorem mtPtsToUninit_zero {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) :
    mtPtsToUninit (Extra := Extra) addr 0 = iprop(emp) := by
  have hfrag : atTid mainTid (fragPtsToUninit addr 0) = {} := by
    apply MtMachineFrag.ext
    · funext t
      simp only [atTid]
      split <;> rfl
    · apply AtomSep.LinuxMemFrag.ext
      · funext a
        change (fragPtsToUninit addr 0).dataMem a = none
        simp [fragPtsToUninit]
      · funext a; rfl
      · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  unfold mtPtsToUninit
  rw [hfrag, ownMtFrag_unit]

@[simp] theorem MtRoFrame.empty_frag : MtRoFrame.empty.frag = {} := by
  unfold MtRoFrame.empty; rfl

@[simp] theorem MtRoFrame.empty_roDom : MtRoFrame.empty.roDom = fun _ => false := by
  unfold MtRoFrame.empty; rfl

@[simp] theorem MtRoFrame.empty_codeDom : MtRoFrame.empty.codeDom = fun _ => false := by
  unfold MtRoFrame.empty; rfl

@[simp] theorem MtRoFrame.ptsToBytes_frag (addr : BitVec 64) (dq : DFrac)
    (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    (MtRoFrame.ptsToBytes addr dq bs hlen).frag = atTid mainTid (fragPtsTo addr dq bs) := by
  unfold MtRoFrame.ptsToBytes; rfl

@[simp] theorem MtRoFrame.ptsToBytes_roDom (addr : BitVec 64) (dq : DFrac)
    (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    (MtRoFrame.ptsToBytes addr dq bs hlen).roDom = addrRangeDom addr bs.length := by
  unfold MtRoFrame.ptsToBytes; rfl

@[simp] theorem MtRoFrame.ptsToBytes_codeDom (addr : BitVec 64) (dq : DFrac)
    (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    (MtRoFrame.ptsToBytes addr dq bs hlen).codeDom = fun _ => false := by
  unfold MtRoFrame.ptsToBytes; rfl

@[simp] theorem MtRoFrame.codeBytes_frag (addr : BitVec 64) (slice : List (BitVec 8))
    (halign : addr.toNat % 4 = 0) (hmod4 : slice.length % 4 = 0)
    (hlen : slice.length ≤ 2 ^ 64) (hpure : codeBytesIsPureSeq slice = true) :
    (MtRoFrame.codeBytes addr slice halign hmod4 hlen hpure).frag = atTid mainTid (fragCodeAt addr slice) := by
  unfold MtRoFrame.codeBytes; rfl

@[simp] theorem MtRoFrame.codeBytes_roDom (addr : BitVec 64) (slice : List (BitVec 8))
    (halign : addr.toNat % 4 = 0) (hmod4 : slice.length % 4 = 0)
    (hlen : slice.length ≤ 2 ^ 64) (hpure : codeBytesIsPureSeq slice = true) :
    (MtRoFrame.codeBytes addr slice halign hmod4 hlen hpure).roDom = addrRangeDom addr slice.length := by
  unfold MtRoFrame.codeBytes; rfl

@[simp] theorem MtRoFrame.codeBytes_codeDom (addr : BitVec 64) (slice : List (BitVec 8))
    (halign : addr.toNat % 4 = 0) (hmod4 : slice.length % 4 = 0)
    (hlen : slice.length ≤ 2 ^ 64) (hpure : codeBytesIsPureSeq slice = true) :
    (MtRoFrame.codeBytes addr slice halign hmod4 hlen hpure).codeDom = addrRangeDom addr slice.length := by
  unfold MtRoFrame.codeBytes; rfl

@[simp] theorem MtRoFrame.codeAtom_frag (atom : CodeAtom) (pl : LinkPlacement) (slice : List (BitVec 8))
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hpure : codeAtomIsPureSeq atom = true) :
    (MtRoFrame.codeAtom atom pl slice hreal hpure).frag = atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice) := by
  unfold MtRoFrame.codeAtom MtRoFrame.codeBytes; rfl

@[simp] theorem MtRoFrame.codeAtom_roDom (atom : CodeAtom) (pl : LinkPlacement) (slice : List (BitVec 8))
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hpure : codeAtomIsPureSeq atom = true) :
    (MtRoFrame.codeAtom atom pl slice hreal hpure).roDom = addrRangeDom (pl.atomAddr atom.id) slice.length := by
  unfold MtRoFrame.codeAtom MtRoFrame.codeBytes; rfl

@[simp] theorem MtRoFrame.codeAtom_codeDom (atom : CodeAtom) (pl : LinkPlacement) (slice : List (BitVec 8))
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hpure : codeAtomIsPureSeq atom = true) :
    (MtRoFrame.codeAtom atom pl slice hreal hpure).codeDom = addrRangeDom (pl.atomAddr atom.id) slice.length := by
  unfold MtRoFrame.codeAtom MtRoFrame.codeBytes; rfl

@[simp] theorem MtRoFrame.sep_frag (r1 r2 : MtRoFrame) :
    (r1.sep r2).frag = r1.frag • r2.frag := by
  unfold MtRoFrame.sep; rfl

@[simp] theorem MtRoFrame.sep_roDom (r1 r2 : MtRoFrame) :
    (r1.sep r2).roDom = fun a => r1.roDom a || r2.roDom a := by
  unfold MtRoFrame.sep; rfl

@[simp] theorem MtRoFrame.sep_codeDom (r1 r2 : MtRoFrame) :
    (r1.sep r2).codeDom = fun a => r1.codeDom a || r2.codeDom a := by
  unfold MtRoFrame.sep; rfl

@[simp] theorem MtRwFrame.empty_dom {Extra : Nat → Iris.GFunctor} :
    (MtRwFrame.empty (Extra := Extra)).dom = fun _ => false := by
  unfold MtRwFrame.empty; rfl

@[simp] theorem MtRwFrame.ptsToBytes_dom {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    (MtRwFrame.ptsToBytes (Extra := Extra) addr bs hlen).dom = addrRangeDom addr bs.length := by
  unfold MtRwFrame.ptsToBytes; rfl

@[simp] theorem MtRwFrame.ptsToUninit_dom {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
    (MtRwFrame.ptsToUninit (Extra := Extra) addr len hlen).dom = addrRangeDom addr len := by
  unfold MtRwFrame.ptsToUninit; rfl

@[simp] theorem MtRwFrame.sep_dom {Extra : Nat → Iris.GFunctor} (r1 r2 : MtRwFrame Extra) :
    (r1.sep r2).dom = fun a => r1.dom a || r2.dom a := by
  unfold MtRwFrame.sep; rfl

@[simp] theorem MtRoFrame.ownFrag_empty {Extra : Nat → Iris.GFunctor} :
    ownMtFrag (Extra := Extra) MtRoFrame.empty.frag = iprop(emp) := by
  unfold MtRoFrame.empty; exact ownMtFrag_unit

@[simp] theorem MtRoFrame.ownFrag_ptsToBytes {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    ownMtFrag (Extra := Extra) (MtRoFrame.ptsToBytes addr dq bs hlen).frag = mtPtsToBytes addr dq bs := by
  unfold MtRoFrame.ptsToBytes; rfl

@[simp] theorem MtRoFrame.ownFrag_codeBytes {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (slice : List (BitVec 8))
    (halign : addr.toNat % 4 = 0) (hmod4 : slice.length % 4 = 0)
    (hlen : slice.length ≤ 2 ^ 64) (hpure : codeBytesIsPureSeq slice = true) :
    ownMtFrag (Extra := Extra) (MtRoFrame.codeBytes addr slice halign hmod4 hlen hpure).frag =
      mtCodeBytes addr slice := by
  unfold MtRoFrame.codeBytes; rfl

@[simp] theorem MtRoFrame.ownFrag_codeAtom {Extra : Nat → Iris.GFunctor}
    (atom : CodeAtom) (pl : LinkPlacement) (slice : List (BitVec 8))
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hpure : codeAtomIsPureSeq atom = true) :
    ownMtFrag (Extra := Extra) (MtRoFrame.codeAtom atom pl slice hreal hpure).frag =
      mtCodeBytes (pl.atomAddr atom.id) slice := by
  unfold MtRoFrame.codeAtom MtRoFrame.codeBytes; rfl

@[simp] theorem MtRoFrame.ownFrag_sep {Extra : Nat → Iris.GFunctor} (r1 r2 : MtRoFrame) :
    ownMtFrag (Extra := Extra) (r1.sep r2).frag =
      iprop(ownMtFrag r1.frag ∗ ownMtFrag r2.frag) := by
  unfold MtRoFrame.sep; exact ownMtFrag_op r1.frag r2.frag

@[simp] theorem MtRwFrame.preProp_empty {Extra : Nat → Iris.GFunctor} :
    (MtRwFrame.empty (Extra := Extra)).preProp = iprop(emp) := by
  unfold MtRwFrame.empty; rfl

@[simp] theorem MtRwFrame.postProp_empty {Extra : Nat → Iris.GFunctor} (m : Memory) :
    (MtRwFrame.empty (Extra := Extra)).postProp m = iprop(emp) := by
  unfold MtRwFrame.empty; rfl

@[simp] theorem MtRwFrame.preProp_ptsToBytes {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    (MtRwFrame.ptsToBytes (Extra := Extra) addr bs hlen).preProp = mtPtsToBytes addr (.own 1) bs := by
  unfold MtRwFrame.ptsToBytes; rfl

@[simp] theorem MtRwFrame.postProp_ptsToBytes {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) (m : Memory) :
    (MtRwFrame.ptsToBytes (Extra := Extra) addr bs hlen).postProp m =
      mtPtsToBytes addr (.own 1) (m.readBytes addr bs.length) := by
  unfold MtRwFrame.ptsToBytes; rfl

@[simp] theorem MtRwFrame.preProp_ptsToUninit {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
    (MtRwFrame.ptsToUninit (Extra := Extra) addr len hlen).preProp = mtPtsToUninit addr len := by
  unfold MtRwFrame.ptsToUninit; rfl

@[simp] theorem MtRwFrame.postProp_ptsToUninit {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) (m : Memory) :
    (MtRwFrame.ptsToUninit (Extra := Extra) addr len hlen).postProp m = mtPtsToUninit addr len := by
  unfold MtRwFrame.ptsToUninit; rfl

@[simp] theorem MtRwFrame.preProp_sep {Extra : Nat → Iris.GFunctor} (r1 r2 : MtRwFrame Extra) :
    (r1.sep r2).preProp = iprop(r1.preProp ∗ r2.preProp) := by
  unfold MtRwFrame.sep; rfl

@[simp] theorem MtRwFrame.postProp_sep {Extra : Nat → Iris.GFunctor} (r1 r2 : MtRwFrame Extra) (m : Memory) :
    (r1.sep r2).postProp m = iprop(r1.postProp m ∗ r2.postProp m) := by
  unfold MtRwFrame.sep; rfl

/-- Extract exact byte-list equality `s.mem.readBytes addr bs.length = bs` from
    `GroundHoldsAt s h (ptsTo addr .full bs ∗ P2)`. -/
theorem groundHoldsAt_ptsTo_full_readBytes {s : Arm64.State} {h : GroundHeap}
    {addr : BitVec 64} {bs : List (BitVec 8)} {P2 : SepProp}
    (hp : GroundHoldsAt s h (ptsTo addr .full bs ∗ P2)) :
    s.mem.readBytes addr bs.length = bs := by
  have hm := hp.matches_mem
  obtain ⟨hlen, h2, _, hsub, _⟩ := hp.peel_ptsTo_full
  refine List.ext_getElem (readBytes_len_eq s.mem addr bs.length) fun i hi1 hi2 => ?_
  rw [readBytes_getElem s.mem addr bs.length i hi2]
  have hsub_idx := add_ofNat_sub_toNat addr hlen hi2
  let h1 : GroundHeap :=
    { phys := fun a => if hlt : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'hlt)) else none }
  have hc1 : (h1.union h2).phys (addr + BitVec.ofNat 64 i) = some (.rw (bs[i]'hi2)) := by
    simp only [h1, GroundHeap.union, hsub_idx, hi2, ↓reduceDIte]
  rcases hsub.1 _ _ hc1 with hmatch | ⟨_, hne, _⟩
  · exact (hm.1 _ _ hmatch).1
  · cases hne

/-- Extract exact byte-list equality `s.mem.readBytes addr bs.length = bs` from
    `GroundHoldsAt s h (ptsTo addr .discarded bs ∗ P2)`. -/
theorem groundHoldsAt_ptsTo_discarded_readBytes {s : Arm64.State} {h : GroundHeap}
    {addr : BitVec 64} {bs : List (BitVec 8)} {P2 : SepProp}
    (hp : GroundHoldsAt s h (ptsTo addr .discarded bs ∗ P2)) :
    s.mem.readBytes addr bs.length = bs := by
  have hm := hp.matches_mem
  obtain ⟨hlen, h2, _, hsub, _⟩ := hp.peel_ptsTo_discarded
  refine List.ext_getElem (readBytes_len_eq s.mem addr bs.length) fun i hi1 hi2 => ?_
  rw [readBytes_getElem s.mem addr bs.length i hi2]
  have hsub_idx := add_ofNat_sub_toNat addr hlen hi2
  let h1 : GroundHeap :=
    { phys := fun a => if hlt : (a - addr).toNat < bs.length then some (.ro (bs[(a - addr).toNat]'hlt)) else none }
  have hc1 : (h1.union h2).phys (addr + BitVec.ofNat 64 i) = some (.ro (bs[i]'hi2)) := by
    simp only [h1, GroundHeap.union, hsub_idx, hi2, ↓reduceDIte]
  rcases hsub.1 _ _ hc1 with hmatch | ⟨_, hne, hmatch⟩
  · exact (hm.1 _ _ hmatch).1
  · cases hne; exact (hm.1 _ _ hmatch).1

/-! ## 5. Public Exported Lifts & 1-Line Call Rules -/

private theorem groundHeap_disjoint_empty (h : GroundHeap) : h.Disjoint GroundHeap.empty :=
  ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl, fun _ _ => Or.inr rfl,
   fun _ _ _ _ hc => by rcases hc with ⟨_, hc⟩ | ⟨hc, _⟩ <;> cases hc⟩

private theorem groundHeap_union_empty (h : GroundHeap) : h.union GroundHeap.empty = h := by
  apply GroundHeap.ext
  · funext a; cases he : h.phys a <;> simp [GroundHeap.union, GroundHeap.empty, he]
  · funext γ; cases he : h.auth γ <;> simp [GroundHeap.union, GroundHeap.empty, he]
  · funext γ k; cases he : h.frag γ k <;> simp [GroundHeap.union, GroundHeap.empty, he]

/-- Core ground lift from a sequential `AtomSep.Reaches` judgment into `wpModeStop m`
    (`twpStop` for `m = .tot` or `wpStop` for `m = .div`) at arbitrary mask `E`, `{Extra}`,
    and arbitrary Iris frame `{F : MtIPropFor Extra}` (carrying persistent invariants, spatial
    ghost tokens, or disjoint heap regions unchanged across the sequential execution).
    - Mutable writable buffers & stack slices live in `rw : MtRwFrame Extra` and unpack on return
      to `rw.postProp sf.mem`.
    - Executable code atoms & shared fractional/discarded read-only buffers live in `ro : MtRoFrame`
      and are held completely intact across the call (preserving exact original `DFrac`s). -/
theorem reaches_ground_to_wpModeStop {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {entryPc : BitVec 64} {rb : MachineRegs}
    {rw : MtRwFrame Extra} {ro : MtRoFrame}
    {F : MtIPropFor Extra}
    {ctx P_pre : SepProp} [SepNoStop P_pre]
    {P_reg : BitVec 64 → MachineRegs → Prop}
    {R_post : BitVec 64 → MachineRegs → SepProp} [∀ pc' rb', SepNoStop (R_post pc' rb')]
    {r0 : ExclRes}
    (hctx : ∀ mem, ro.MinMemOk mem → memPool mem ro.roDom ⊢ |==> ctx)
    (hpre : ∀ mem, rw.MinMemOk mem → ro.MinMemOk mem →
      (memPool mem rw.dom ∗ memPool mem ro.roDom) ⊢ |==> P_pre)
    (hreaches : Reaches (fun _ => False) entryPc
      (ctx ∗ regsOwn rb ∗ P_pre)
      (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb'))
    (hcont : ∀ (sf : Arm64.State) (h_post : GroundHeap),
      sf.status = .Running →
      P_reg sf.pc (MachineRegs.ofState sf) →
      h_post.Matches sf.mem →
      GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf)) →
      iprop(F ∗
            regsOwnAt (Extra := Extra) tid (MachineRegs.ofState sf) ∗
            rw.postProp sf.mem ∗
            ownMtFrag ro.frag ∗
            erasedTrace ∗
            exclMonAt tid none) ⊢
        wpModeStop (Extra := Extra) m Program.pureMem stop tid E sf.pc) :
    iprop(F ∗
          regsOwnAt (Extra := Extra) tid rb ∗
          rw.preProp ∗
          ownMtFrag ro.frag ∗
          erasedTrace ∗
          exclMonAt tid r0) ⊢
      wpModeStop (Extra := Extra) m Program.pureMem stop tid E entryPc := by
  refine wpModeStop_peek_state fun ms ts hwf hge hts hrun hpc haw => ?_
  -- Step 1: Extract `UserVaMapped`, `MtSigStateInv`, `MachineRegs.ofState (ms.toThreadSingle ts) = rb`,
  -- and `MtMachineRelProp ms ro.frag`.
  have hbase_agree :
      Iris.BI.Entails
        iprop((F ∗ regsOwnAt (Extra := Extra) tid rb ∗ rw.preProp ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid r0) ∗
              ownMtStateAuth ms)
        iprop(⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧
               MachineRegs.ofState (ms.toThreadSingle ts) = rb ∧
               MtMachineRelProp ms ro.frag⌝) := by
    have hpick :
        Iris.BI.Entails
          iprop((F ∗ regsOwnAt (Extra := Extra) tid rb ∗ rw.preProp ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid r0) ∗
                ownMtStateAuth ms)
          iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragRegs rb) • ro.frag)) := by
      rw [regsOwnAt_eq, ownMtFrag_op]
      have hre :
          Iris.BI.Entails
            iprop((F ∗ ownMtFrag (Extra := Extra) (atTid tid (fragRegs rb)) ∗ rw.preProp ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid r0) ∗
                  ownMtStateAuth ms)
            iprop((ownMtStateAuth ms ∗ (ownMtFrag (atTid tid (fragRegs rb)) ∗ ownMtFrag ro.frag)) ∗
                  (F ∗ rw.preProp ∗ erasedTrace ∗ exclMonAt tid r0)) :=
        entails_of_eq_u (by ac_rfl)
      exact hre.trans sep_elim_left
    refine hpick.trans ((ownMtStateAuth_frag_agree ms _).trans (pure_elim' fun ⟨hva, hsig, hrel⟩ => pure_intro ?_))
    exact ⟨hva, hsig,
      regs_eq_of_mtRel hts (mtMachineRelProp_mono_left hrel),
      mtMachineRelProp_mono_right hrel⟩
  refine pure_elim_keep_u hbase_agree fun ⟨hva, hsig, hrb_eq, hrel_ro0⟩ => ?_
  have hfpcr_agree :
      Iris.BI.Entails
        iprop((F ∗ regsOwnAt (Extra := Extra) tid rb ∗ rw.preProp ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid r0) ∗
              ownMtStateAuth ms)
        iprop(⌜MtFpcrInv ms⌝) :=
    sep_elim_right.trans (ownMtStateAuth_fpcrInv ms)
  refine pure_elim_keep_u hfpcr_agree fun hfpcr0 => ?_
  have hmov_agree :
      Iris.BI.Entails
        iprop((F ∗ regsOwnAt (Extra := Extra) tid rb ∗ rw.preProp ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid r0) ∗
              ownMtStateAuth ms)
        iprop(⌜MtMovprfxInv ms⌝) :=
    sep_elim_right.trans (ownMtStateAuth_movprfxInv ms)
  refine pure_elim_keep_u hmov_agree fun hmov0 => ?_
  -- Step 2: Materialize `rw.preProp` into `rwMemFrag rw.dom ms.shared.mem` and mint discarded `tpidrEl0`.
  have hre_mat :
      Iris.BI.Entails
        iprop((F ∗ regsOwnAt (Extra := Extra) tid rb ∗ rw.preProp ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid r0) ∗
              ownMtStateAuth ms)
        iprop((ownMtStateAuth ms ∗ rw.preProp) ∗
              (F ∗ regsOwnAt tid rb ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid r0)) :=
    entails_of_eq_u (by ac_rfl)
  refine hre_mat.trans ((sep_mono (rw.materialize ms tid ts hts hva hsig) .rfl).trans (bupd_frame_right.trans ((bupd_mono ?_).trans bupd_trans)))
  refine sep_assoc.mp.trans (sep_pure_elim_l_u fun ⟨hdomValid, hpreMatch⟩ => ?_)
  have hre_tp :
      Iris.BI.Entails
        iprop((ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (atTid tid (rwMemFrag rw.dom ms.shared.mem))) ∗
              (F ∗ regsOwnAt tid rb ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid r0))
        iprop(ownMtStateAuth ms ∗
              (F ∗ ownMtFrag (atTid tid (rwMemFrag rw.dom ms.shared.mem)) ∗
               regsOwnAt tid rb ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid r0)) :=
    entails_of_eq_u (by ac_rfl)
  refine hre_tp.trans ((sep_mono (ownMtStateAuth_bupd_tpidr_discarded hts) .rfl).trans (bupd_frame_right.trans ((bupd_mono ?_).trans bupd_trans)))
  -- Step 3: Extract `MtMachineRelProp ms (atTid tid (rwMemFrag rw.dom ms.shared.mem) • ro.frag)`
  -- so we get disjointness of `ro.roDom` and `rw.dom` plus agreement on `rw.dom`.
  have hrw_ro_agree :
      Iris.BI.Entails
        iprop((ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (atTid tid (fragTpidr .discard ts.tpidrEl0))) ∗
              (F ∗ ownMtFrag (atTid tid (rwMemFrag rw.dom ms.shared.mem)) ∗
               regsOwnAt tid rb ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid r0))
        iprop(⌜MtMachineRelProp ms (atTid tid (rwMemFrag rw.dom ms.shared.mem) • ro.frag)⌝) := by
    have hpick :
        Iris.BI.Entails
          iprop((ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (atTid tid (fragTpidr .discard ts.tpidrEl0))) ∗
                (F ∗ ownMtFrag (atTid tid (rwMemFrag rw.dom ms.shared.mem)) ∗
                 regsOwnAt tid rb ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid r0))
          iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (rwMemFrag rw.dom ms.shared.mem) • ro.frag)) := by
      rw [ownMtFrag_op]
      have hre :
          Iris.BI.Entails
            iprop((ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (atTid tid (fragTpidr .discard ts.tpidrEl0))) ∗
                  (F ∗ ownMtFrag (atTid tid (rwMemFrag rw.dom ms.shared.mem)) ∗
                   regsOwnAt tid rb ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid r0))
            iprop((ownMtStateAuth ms ∗ (ownMtFrag (atTid tid (rwMemFrag rw.dom ms.shared.mem)) ∗ ownMtFrag ro.frag)) ∗
                  (F ∗ ownMtFrag (atTid tid (fragTpidr .discard ts.tpidrEl0)) ∗ regsOwnAt tid rb ∗ erasedTrace ∗ exclMonAt tid r0)) :=
        entails_of_eq_u (by ac_rfl)
      exact hre.trans sep_elim_left
    exact hpick.trans ((ownMtStateAuth_frag_agree ms _).trans (pure_mono fun ⟨_, _, hrel⟩ => hrel))
  refine pure_elim_keep_u hrw_ro_agree fun hrel_rw_ro => ?_
  have hdisj_ro_rw : ∀ a, ro.roDom a = true → rw.dom a = false :=
    ro.disjoint_rw ms tid rw.dom ms.shared.mem hrel_rw_ro
  have hdisj_bool : ∀ a, !(rw.dom a && ro.roDom a) = true := fun a => by
    cases h1 : rw.dom a <;> cases h2 : ro.roDom a <;> try rfl
    have := hdisj_ro_rw a h2; rw [h1] at this; cases this
  have hrw_agree0 := rwMemFrag_agree hts (mtMachineRelProp_mono_left hrel_rw_ro)
  -- Step 4: Construct minimal isolated state `s0` agreeing with `ms.shared.mem` on `rw.dom` and `ro.roDom`.
  let m_min : Memory := minimalMem rw.dom ro.roDom ro.codeDom ms.shared.mem
  let s0 : Arm64.State := { ms.toThreadSingle ts with mem := m_min, tbi0 := false, icache := fun _ => .synced }
  have hs0_run : s0.status = .Running := hrun
  have hs0_pc : s0.pc = entryPc := hpc
  have hs0_tbi0 : s0.tbi0 = false := rfl
  have hs0_fpcr : s0.fpcr = 0#32 := mtFpcrInv_toThreadSingle hfpcr0 hts
  have hs0_mov : s0.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov0 hts
  have hs0_rb : MachineRegs.ofState s0 = rb := by
    have hmr_eq : MachineRegs.ofState s0 = MachineRegs.ofState (ms.toThreadSingle ts) := rfl
    exact hmr_eq.trans hrb_eq
  have hs0_va : UserVaMapped s0.mem := by
    refine minimalMem_userVaMapped hva fun a ha => ?_
    rcases ha with hrw | hro
    · rw [(hrw_agree0 a hrw).1]; rfl
    · have hr := (ro.ro_agree ms hrel_ro0 a hro).2.1
      cases hp : ms.shared.mem.perm a with
      | none => rw [hp] at hr; cases hr
      | some p => cases p <;> rfl
  have hs0_sig : AtomSep.SigStateInvState s0 := mtSigStateInv_toThreadSingle hsig hts
  have hrw_min : ∀ a, rw.dom a = true → s0.mem.perm a = some Perm.rw ∧ s0.mem.isLazyFree a = false :=
    fun a ha => ⟨(minimalMem_rw ha).1, (minimalMem_rw ha).2.1⟩
  have hro_min : ∀ a, rw.dom a = false → ro.roDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧ s0.mem.isLazyFree a = false := by
    intro a hnrw hro
    obtain ⟨hp, hlf, _⟩ := minimalMem_ro (codeDom := ro.codeDom) (m_real := ms.shared.mem) hnrw hro
    cases hc : ro.codeDom a with
    | true => exact ⟨Or.inl (by simpa [hc] using hp), hlf⟩
    | false => exact ⟨Or.inr (by simpa [hc] using hp), hlf⟩
  have hout_min : ∀ a, rw.dom a = false → ro.roDom a = false → s0.mem.cells a = none :=
    fun a hnrw hnro => minimalMem_out hnrw hnro
  have hro_min_ok : ro.MinMemOk s0.mem := by
    refine ⟨fun a hro => ?_, ?_⟩
    · have hnrw := hdisj_ro_rw a hro
      obtain ⟨hp, hlf, _⟩ := minimalMem_ro (codeDom := ro.codeDom) (m_real := ms.shared.mem) hnrw hro
      refine ⟨?_, fun hc => by simpa [hc] using hp, hlf⟩
      cases hc : ro.codeDom a with
      | true => exact Or.inl (by simpa [hc] using hp)
      | false => exact Or.inr (by simpa [hc] using hp)
    · exact ro.ro_bytes_eq ms.shared.mem s0.mem
        (fun a hro => ((minimalMem_ro (hdisj_ro_rw a hro) hro).2.2).symm)
        (ro.ro_bytes ms hrel_ro0)
  have hrw_min_ok : rw.MinMemOk s0.mem :=
    ⟨hrw_min, hdomValid,
     rw.preMatches_eq ms.shared.mem s0.mem (fun a hrw => ((minimalMem_rw hrw).2.2).symm) hpreMatch⟩
  have hfrozen : ∀ a, ro.roDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧ s0.mem.isLazyFree a = false :=
    fun a hro => hro_min a (hdisj_ro_rw a hro) hro
  -- Step 5: Materialize `GroundHoldsAt s0 h_pre P_pre` and run `Reaches.ground_adequacy_stepReaches`.
  have hpool_pre : memPool s0.mem (fun a => rw.dom a || ro.roDom a) ⊢ |==> P_pre := by
    rw [AtomSep.memPool_disjoint s0.mem hdisj_bool]
    exact hpre s0.mem hrw_min_ok hro_min_ok
  obtain ⟨h_pre, hm_pre, hholds_pre⟩ :=
    AtomSep.GroundHoldsAt.of_memPool_bupd hs0_va hs0_sig hpool_pre (fun _ => rfl) hs0_fpcr hs0_mov
  have hsr := AtomSep.Reaches.ground_adequacy_stepReaches
    (s0 := s0) (entryPc := entryPc) (h_pre := h_pre) (h_frame := GroundHeap.empty)
    (frozenDom := ro.roDom) (ctx := ctx) (P_pre := P_pre) (P_reg := P_reg) (R_post := R_post)
    hs0_run hs0_pc hs0_va hs0_sig
    (groundHeap_disjoint_empty h_pre)
    (by rw [groundHeap_union_empty]; exact hm_pre)
    hfrozen
    (hctx s0.mem hro_min_ok)
    hholds_pre
    (by rw [hs0_rb]; exact hreaches)
    (fun _ _ _ => rfl)
  -- Step 6: Lift `StepReaches` into `wpModeStop m` via `stepReaches_local_to_wpModeStop`,
  -- then unpack `rwMemFrag rw.dom sf.mem` back to `rw.postProp sf.mem` via `wpModeStop_peek_state`.
  let f_ro_hw : MtMachineFrag := ro.frag • fragCpuBits s0.cpu
  have hro_agree_all : ∀ ms1, MtMachineRelProp ms1 f_ro_hw → ∀ a, rw.dom a = false → ro.roDom a = true →
      ms1.shared.mem.read8 a = s0.mem.read8 a ∧
      ms1.shared.mem.isLazyFree a = false ∧
      (ms1.shared.mem.perm a).r = true ∧
      (s0.mem.perm a = some Perm.rx → ms1.shared.mem.perm a = some Perm.rx ∧ ms1.shared.icache a = .synced) := by
    intro ms1 hrel1' a hnrw hro
    have hrel1 : MtMachineRelProp ms1 ro.frag := mtMachineRelProp_mono_left hrel1'
    obtain ⟨hlf, hpr, hrx⟩ := ro.ro_agree ms1 hrel1 a hro
    obtain ⟨hp_min, _, hr8_min⟩ := minimalMem_ro (codeDom := ro.codeDom) (m_real := ms.shared.mem) hnrw hro
    refine ⟨(ro.ro_read8_eq ms1 ms hrel1 hrel_ro0 a hro).trans hr8_min.symm, hlf, hpr, fun hmin_rx => ?_⟩
    cases hc : ro.codeDom a with
    | true => exact ⟨hrx hc, ro.code_icache ms1 hrel1 a hc⟩
    | false => rw [hc] at hp_min; rw [hp_min] at hmin_rx; cases hmin_rx
  have hf_ro_hw : ∀ ms1, MtHwMonRel .conc ms1 f_ro_hw → ms1.shared.cpu = s0.cpu := by
    intro ms1 hhw1'
    have hhw1 := mtHwMonRel_mono_right hhw1'
    exact (AtomSep.cpuProfileToBits_injective
      (congrArg DiscreteVal.val (Iris.Agree.toAgree_inj (hhw1.2.2.2 _ rfl)))).symm
  have hfetch_pure : ∀ pc inst, Program.pureMem.fetchMem s0.mem pc = some inst → isPureSeqInstr inst = true :=
    minimalMem_fetch_pure (ro.code_pure ms hrel_ro0) fun a hc =>
      (ro.ro_agree ms hrel_ro0 a (ro.code_sub_ro a hc)).2.2 hc
  have hlift := stepReaches_local_to_wpModeStop (Extra := Extra) (m := m) (stop := stop)
    (tid := tid) (E := E) (rwDom := rw.dom) (roDom := ro.roDom) (f_ro := f_ro_hw) (F := F)
    (hdone_run := fun _ ⟨_, hr, _⟩ => hr)
    hsr hs0_va hs0_tbi0 hs0_fpcr hs0_mov hf_ro_hw hrw_min hro_min hout_min hro_agree_all hfetch_pure r0
    (fun sf ⟨h_post, hsf_run, hsf_reg, _, hsf_match, hsf_holds⟩ _ => by
      rw [groundHeap_union_empty] at hsf_match
      refine wpModeStop_peek_state fun ms' ts' _ _ hts' _ _ _ => ?_
      have hval_ext :
          Iris.BI.Entails
            iprop((F ∗
                   regsOwnAt (Extra := Extra) tid (MachineRegs.ofState sf) ∗
                   ownMtFrag (atTid tid (fragTpidr .discard sf.tpidrEl0)) ∗
                   ownMtFrag (atTid tid (rwMemFrag rw.dom sf.mem)) ∗
                   ownMtFrag f_ro_hw ∗ erasedTrace ∗ exclMonAt tid none) ∗
                  ownMtStateAuth ms')
            iprop(⌜UserVaMapped ms'.shared.mem ∧ MtSigStateInv ms'⌝) :=
        sep_elim_right.trans (ownMtStateAuth_valid ms')
      refine pure_elim_keep_u hval_ext fun ⟨hva', hsig'⟩ => ?_
      dsimp only [f_ro_hw]
      rw [ownMtFrag_op]
      have hre_unp :
          Iris.BI.Entails
            iprop((F ∗
                   regsOwnAt (Extra := Extra) tid (MachineRegs.ofState sf) ∗
                   ownMtFrag (atTid tid (fragTpidr .discard sf.tpidrEl0)) ∗
                   ownMtFrag (atTid tid (rwMemFrag rw.dom sf.mem)) ∗
                   (ownMtFrag ro.frag ∗ ownMtFrag (fragCpuBits s0.cpu)) ∗
                   erasedTrace ∗ exclMonAt tid none) ∗
                  ownMtStateAuth ms')
            iprop((ownMtStateAuth ms' ∗ ownMtFrag (atTid tid (rwMemFrag rw.dom sf.mem))) ∗
                  (F ∗ regsOwnAt tid (MachineRegs.ofState sf) ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid none) ∗
                  (ownMtFrag (atTid tid (fragTpidr .discard sf.tpidrEl0)) ∗
                   ownMtFrag (fragCpuBits s0.cpu))) :=
        entails_of_eq_u (by ac_rfl)
      refine hre_unp.trans ((sep_mono (rw.unpack ms' tid ts' sf.mem hts' hva' hsig' hdomValid) .rfl).trans (bupd_frame_right.trans (bupd_mono ?_)))
      have hre_fin :
          Iris.BI.Entails
            iprop((ownMtStateAuth (Extra := Extra) ms' ∗ rw.postProp sf.mem) ∗
                  (F ∗ regsOwnAt tid (MachineRegs.ofState sf) ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid none) ∗
                  (ownMtFrag (atTid tid (fragTpidr .discard sf.tpidrEl0)) ∗
                   ownMtFrag (fragCpuBits s0.cpu)))
            iprop(ownMtStateAuth ms' ∗
                  (F ∗ regsOwnAt tid (MachineRegs.ofState sf) ∗ rw.postProp sf.mem ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid none)) := by
        have hre0 :
            Iris.BI.Entails
              iprop((ownMtStateAuth (Extra := Extra) ms' ∗ rw.postProp sf.mem) ∗
                    (F ∗ regsOwnAt tid (MachineRegs.ofState sf) ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid none) ∗
                    (ownMtFrag (atTid tid (fragTpidr .discard sf.tpidrEl0)) ∗
                     ownMtFrag (fragCpuBits s0.cpu)))
              iprop((ownMtStateAuth ms' ∗
                     (F ∗ regsOwnAt tid (MachineRegs.ofState sf) ∗ rw.postProp sf.mem ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid none)) ∗
                    (ownMtFrag (atTid tid (fragTpidr .discard sf.tpidrEl0)) ∗
                     ownMtFrag (fragCpuBits s0.cpu))) :=
          entails_of_eq_u (by ac_rfl)
        exact hre0.trans sep_elim_left
      exact hre_fin.trans (sep_mono .rfl (hcont sf h_post hsf_run hsf_reg hsf_match hsf_holds)))
  have hrw_s0_eq : rwMemFrag rw.dom s0.mem = rwMemFrag rw.dom ms.shared.mem := by
    apply AtomSep.MachineFragCore.ext <;> try rfl
    funext a
    change (if rw.dom a then _ else none) = (if rw.dom a then _ else none)
    cases ha : rw.dom a with
    | false => rfl
    | true =>
      have hr8 : s0.mem.read8 a = ms.shared.mem.read8 a := (minimalMem_rw ha).2.2
      simp only [hr8]
  have hs0_tp : s0.tpidrEl0 = ts.tpidrEl0 := rfl
  rw [hs0_pc, hs0_rb, hs0_tp, hrw_s0_eq] at hlift
  have hre_zc :
      Iris.BI.Entails
        iprop((ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (atTid tid (fragTpidr .discard ts.tpidrEl0))) ∗
              (F ∗ ownMtFrag (atTid tid (rwMemFrag rw.dom ms.shared.mem)) ∗
               regsOwnAt tid rb ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid r0))
        iprop(ownMtStateAuth ms ∗
              (F ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (fragTpidr .discard ts.tpidrEl0)) ∗
               ownMtFrag (atTid tid (rwMemFrag rw.dom ms.shared.mem)) ∗
               ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid r0)) :=
    entails_of_eq_u (by ac_rfl)
  refine hre_zc.trans ((sep_mono (ownMtStateAuth_bupd_cpuBits ms) .rfl).trans (bupd_frame_right.trans (bupd_mono ?_)))
  have hre_go :
      Iris.BI.Entails
        iprop((ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (fragCpuBits ms.shared.cpu)) ∗
              (F ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (fragTpidr .discard ts.tpidrEl0)) ∗
               ownMtFrag (atTid tid (rwMemFrag rw.dom ms.shared.mem)) ∗
               ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid r0))
        iprop(ownMtStateAuth ms ∗
              (F ∗ regsOwnAt tid rb ∗ ownMtFrag (atTid tid (fragTpidr .discard ts.tpidrEl0)) ∗
               ownMtFrag (atTid tid (rwMemFrag rw.dom ms.shared.mem)) ∗
               ownMtFrag f_ro_hw ∗ erasedTrace ∗ exclMonAt tid r0)) := by
    dsimp only [f_ro_hw]
    rw [ownMtFrag_op]
    exact entails_of_eq_u (by ac_rfl)
  exact hre_go.trans (sep_mono .rfl hlift)

/-- Specialization of `reaches_ground_to_wpModeStop` for total-correctness `twpStop`. -/
theorem reaches_ground_to_twpStop {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {entryPc : BitVec 64} {rb : MachineRegs}
    {rw : MtRwFrame Extra} {ro : MtRoFrame}
    {F : MtIPropFor Extra}
    {ctx P_pre : SepProp} [SepNoStop P_pre]
    {P_reg : BitVec 64 → MachineRegs → Prop}
    {R_post : BitVec 64 → MachineRegs → SepProp} [∀ pc' rb', SepNoStop (R_post pc' rb')]
    {r0 : ExclRes}
    (hctx : ∀ mem, ro.MinMemOk mem → memPool mem ro.roDom ⊢ |==> ctx)
    (hpre : ∀ mem, rw.MinMemOk mem → ro.MinMemOk mem →
      (memPool mem rw.dom ∗ memPool mem ro.roDom) ⊢ |==> P_pre)
    (hreaches : Reaches (fun _ => False) entryPc
      (ctx ∗ regsOwn rb ∗ P_pre)
      (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb'))
    (hcont : ∀ (sf : Arm64.State) (h_post : GroundHeap),
      sf.status = .Running →
      P_reg sf.pc (MachineRegs.ofState sf) →
      h_post.Matches sf.mem →
      GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf)) →
      iprop(F ∗
            regsOwnAt (Extra := Extra) tid (MachineRegs.ofState sf) ∗
            rw.postProp sf.mem ∗
            ownMtFrag ro.frag ∗
            erasedTrace ∗
            exclMonAt tid none) ⊢
        twpStop (Extra := Extra) Program.pureMem stop tid E sf.pc) :
    iprop(F ∗
          regsOwnAt (Extra := Extra) tid rb ∗
          rw.preProp ∗
          ownMtFrag ro.frag ∗
          erasedTrace ∗
          exclMonAt tid r0) ⊢
      twpStop (Extra := Extra) Program.pureMem stop tid E entryPc := by
  simpa only [wpModeStop_tot] using
    reaches_ground_to_wpModeStop (m := .tot) (F := F) hctx hpre hreaches (fun sf h_post h1 h2 h3 h4 => by
      simpa only [wpModeStop_tot] using hcont sf h_post h1 h2 h3 h4)

/-- Specialization of `reaches_ground_to_wpModeStop` for partial-correctness `wpStop`. -/
theorem reaches_ground_to_wpStop {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {entryPc : BitVec 64} {rb : MachineRegs}
    {rw : MtRwFrame Extra} {ro : MtRoFrame}
    {F : MtIPropFor Extra}
    {ctx P_pre : SepProp} [SepNoStop P_pre]
    {P_reg : BitVec 64 → MachineRegs → Prop}
    {R_post : BitVec 64 → MachineRegs → SepProp} [∀ pc' rb', SepNoStop (R_post pc' rb')]
    {r0 : ExclRes}
    (hctx : ∀ mem, ro.MinMemOk mem → memPool mem ro.roDom ⊢ |==> ctx)
    (hpre : ∀ mem, rw.MinMemOk mem → ro.MinMemOk mem →
      (memPool mem rw.dom ∗ memPool mem ro.roDom) ⊢ |==> P_pre)
    (hreaches : Reaches (fun _ => False) entryPc
      (ctx ∗ regsOwn rb ∗ P_pre)
      (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb'))
    (hcont : ∀ (sf : Arm64.State) (h_post : GroundHeap),
      sf.status = .Running →
      P_reg sf.pc (MachineRegs.ofState sf) →
      h_post.Matches sf.mem →
      GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf)) →
      iprop(F ∗
            regsOwnAt (Extra := Extra) tid (MachineRegs.ofState sf) ∗
            rw.postProp sf.mem ∗
            ownMtFrag ro.frag ∗
            erasedTrace ∗
            exclMonAt tid none) ⊢
        wpStop (Extra := Extra) Program.pureMem stop tid E sf.pc) :
    iprop(F ∗
          regsOwnAt (Extra := Extra) tid rb ∗
          rw.preProp ∗
          ownMtFrag ro.frag ∗
          erasedTrace ∗
          exclMonAt tid r0) ⊢
      wpStop (Extra := Extra) Program.pureMem stop tid E entryPc := by
  simpa only [wpModeStop_div] using
    reaches_ground_to_wpModeStop (m := .div) (F := F) hctx hpre hreaches (fun sf h_post h1 h2 h3 h4 => by
      simpa only [wpModeStop_div] using hcont sf h_post h1 h2 h3 h4)

/-- Lift an existing sequential `AbiCallOk` contract directly into `wpModeStop m` at `entryPc`,
    preserving an arbitrary Iris frame `{F : MtIPropFor Extra}` intact across the call.
    Supports both `cap = 0` (`stackNeed = 0`, where `mtPtsToUninit _ 0 = emp`) and `cap > 0`,
    mutable RW buffers (`rw`), and shared fractional/discarded RO buffers (`ro`, returned intact). -/
theorem abiCallOk_ground_to_wpModeStop {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {entryPc : BitVec 64} {rb : MachineRegs}
    {cap : Nat} {rw : MtRwFrame Extra} {ro : MtRoFrame}
    {F : MtIPropFor Extra}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    [SepNoStop (spec.pre rb)] [∀ rb', SepNoStop (spec.post rb rb')]
    {r0 : ExclRes}
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap_need : spec.stackNeed ≤ cap)
    (hcap_le : cap ≤ rb.sp.toNat)
    (hctx : ∀ mem, ro.MinMemOk mem → memPool mem ro.roDom ⊢ |==> ctx)
    (hpre : ∀ mem, rw.MinMemOk mem → ro.MinMemOk mem →
      (memPool mem rw.dom ∗ memPool mem ro.roDom) ⊢ |==> spec.pre rb)
    (hok : AbiCallOk (fun _ => False) entryPc ctx spec flavor)
    (hcont : ∀ (sf : Arm64.State) (h_post : GroundHeap),
      sf.status = .Running →
      CalleeSavedPreservedFor flavor rb (MachineRegs.ofState sf) →
      h_post.Matches sf.mem →
      GroundHoldsAt sf h_post (spec.post rb (MachineRegs.ofState sf)) →
      iprop(F ∗
            regsOwnAt (Extra := Extra) tid (MachineRegs.ofState sf) ∗
            mtPtsToUninit (rb.sp - BitVec.ofNat 64 cap) cap ∗
            rw.postProp sf.mem ∗
            ownMtFrag ro.frag ∗
            erasedTrace ∗
            exclMonAt tid none) ⊢
        wpModeStop (Extra := Extra) m Program.pureMem stop tid E rb.x30) :
    iprop(F ∗
          regsOwnAt (Extra := Extra) tid rb ∗
          mtPtsToUninit (rb.sp - BitVec.ofNat 64 cap) cap ∗
          rw.preProp ∗
          ownMtFrag ro.frag ∗
          erasedTrace ∗
          exclMonAt tid r0) ⊢
      wpModeStop (Extra := Extra) m Program.pureMem stop tid E entryPc := by
  let hcap64 : cap ≤ 2 ^ 64 := by have := rb.sp.isLt; omega
  let rwStack : MtRwFrame Extra := MtRwFrame.ptsToUninit (rb.sp - BitVec.ofNat 64 cap) cap hcap64
  let rwFull : MtRwFrame Extra := rwStack.sep rw
  have hreaches_raw := (AtomSep.AbiCallOk.def_iff.mp hok) rb cap hsp hcap_need
  have hreaches :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn rb ∗ (StackBelow rb.sp cap ∗ spec.pre rb))
        (fun pc' => ∃ₛ rb', ⌜pc' = rb.x30 ∧ CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ (StackBelow rb.sp cap ∗ spec.post rb rb')) := by
    refine AtomSep.Reaches.conseq AtomSep.Entails.rfl ?_ hreaches_raw
    intro pc'
    refine AtomSep.pure_sepConj_elim_left fun hpc' => ?_
    refine AtomSep.sepExists_elim fun rb' => ?_
    refine AtomSep.pure_sepConj_elim_left fun hcs => ?_
    refine AtomSep.Entails.trans ?_
      (AtomSep.sepExists_intro (fun r => ⌜pc' = rb.x30 ∧ CalleeSavedPreservedFor flavor rb r⌝ ∗
        regsOwn r ∗ (StackBelow rb.sp cap ∗ spec.post rb r)) rb')
    exact AtomSep.pure_sepConj_intro_left ⟨hpc', hcs⟩ AtomSep.Entails.rfl
  have hpre_full : ∀ mem, rwFull.MinMemOk mem → ro.MinMemOk mem →
      (memPool mem rwFull.dom ∗ memPool mem ro.roDom) ⊢ |==> (StackBelow rb.sp cap ∗ spec.pre rb) := by
    intro mem hmin_rw hmin_ro
    have hdisj : ∀ a, !(rwStack.dom a && rw.dom a) = true := by
      dsimp only [rwFull] at hmin_rw
      unfold MtRwFrame.MinMemOk MtRwFrame.sep at hmin_rw
      exact hmin_rw.2.1.2.2
    have hdom_eq : rwFull.dom = fun a => rwStack.dom a || rw.dom a := rfl
    rw [hdom_eq, AtomSep.memPool_disjoint mem hdisj, AtomSep.sepConj_assoc]
    exact AtomSep.Entails.trans
      (AtomSep.sepConj_mono
        (MtRwFrame.memPool_stackBelow hcap_le hmin_rw.sep_left)
        (hpre mem hmin_rw.sep_right hmin_ro))
      (AtomSep.bupd_sepConj _ _)
  have hmain := reaches_ground_to_wpModeStop (Extra := Extra) (m := m) (stop := stop)
    (tid := tid) (E := E) (entryPc := entryPc) (rb := rb)
    (rw := rwFull) (ro := ro) (F := F) (ctx := ctx) (P_pre := StackBelow rb.sp cap ∗ spec.pre rb)
    (P_reg := fun pc' rb' => pc' = rb.x30 ∧ CalleeSavedPreservedFor flavor rb rb')
    (R_post := fun _ rb' => StackBelow rb.sp cap ∗ spec.post rb rb')
    (r0 := r0) hctx hpre_full hreaches
    (fun sf h_post hsf_run ⟨hsf_pc, hsf_cs⟩ _ hsf_holds => by
      rw [hsf_pc]
      unfold StackBelow at hsf_holds
      rw [AtomSep.sepConj_assoc] at hsf_holds
      obtain ⟨_, hholds1⟩ := hsf_holds.pure_sep_elim
      obtain ⟨_, h_post', _, _, hholds2⟩ := hholds1.peel_ptsToUninit
      have hre_post :
          Iris.BI.Entails
            iprop(F ∗ regsOwnAt (Extra := Extra) tid (MachineRegs.ofState sf) ∗
                  rwFull.postProp sf.mem ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid none)
            iprop(F ∗ regsOwnAt tid (MachineRegs.ofState sf) ∗
                  mtPtsToUninit (rb.sp - BitVec.ofNat 64 cap) cap ∗
                  rw.postProp sf.mem ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid none) :=
        entails_of_eq_u (by simp only [rwFull, rwStack, MtRwFrame.postProp_sep, MtRwFrame.postProp_ptsToUninit]; ac_rfl)
      exact hre_post.trans (hcont sf h_post' hsf_run hsf_cs hholds2.matches_mem hholds2))
  have hre_pre :
      Iris.BI.Entails
        iprop(F ∗ regsOwnAt (Extra := Extra) tid rb ∗
              mtPtsToUninit (rb.sp - BitVec.ofNat 64 cap) cap ∗
              rw.preProp ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid r0)
        iprop(F ∗ regsOwnAt tid rb ∗ rwFull.preProp ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid r0) :=
    entails_of_eq_u (by simp only [rwFull, rwStack, MtRwFrame.preProp_sep, MtRwFrame.preProp_ptsToUninit]; ac_rfl)
  exact hre_pre.trans hmain

/-- 1-line `BL` call rule lifting any sequential `AbiCallOk` contract directly inside `wpModeStop m`,
    preserving an arbitrary Iris frame `{F : MtIPropFor Extra}` intact across the call.
    Steps `BL` at `pc`, runs the pure-sequential callee via `abiCallOk_ground_to_wpModeStop`, and
    resumes at `pc + 4#64` with `F`, callee-saved registers preserved, `rw` unpacked, and `ro` +
    `codeWord` returned completely intact (including exact fractional `DFrac`s). -/
theorem mtWpU_bl_abiCallOk_ground {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc entryPc : BitVec 64} {blWord : BitVec 32} {rb : MachineRegs}
    {cap : Nat} {rw : MtRwFrame Extra} {ro : MtRoFrame}
    {F : MtIPropFor Extra}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    [SepNoStop (spec.pre { rb with x30 := pc + 4#64 })]
    [∀ rb', SepNoStop (spec.post { rb with x30 := pc + 4#64 } rb')]
    {r0 : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode blWord = some (.bl (entryPc - pc)))
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap_need : spec.stackNeed ≤ cap)
    (hcap_le : cap ≤ rb.sp.toNat)
    (hctx : ∀ mem, ro.MinMemOk mem → memPool mem ro.roDom ⊢ |==> ctx)
    (hpre : ∀ mem, rw.MinMemOk mem → ro.MinMemOk mem →
      (memPool mem rw.dom ∗ memPool mem ro.roDom) ⊢ |==> spec.pre { rb with x30 := pc + 4#64 })
    (hok : AbiCallOk (fun _ => False) entryPc ctx spec flavor)
    (hcont : ∀ (sf : Arm64.State) (h_post : GroundHeap),
      sf.status = .Running →
      CalleeSavedPreservedFor flavor rb (MachineRegs.ofState sf) →
      h_post.Matches sf.mem →
      GroundHoldsAt sf h_post (spec.post { rb with x30 := pc + 4#64 } (MachineRegs.ofState sf)) →
      iprop(F ∗
            codeWord (Extra := Extra) pc blWord ∗
            regsOwnAt tid (MachineRegs.ofState sf) ∗
            mtPtsToUninit (rb.sp - BitVec.ofNat 64 cap) cap ∗
            rw.postProp sf.mem ∗
            ownMtFrag ro.frag ∗
            erasedTrace ∗
            exclMonAt tid none) ⊢
        wpModeStop (Extra := Extra) m Program.pureMem stop tid E (pc + 4#64)) :
    iprop(F ∗
          codeWord (Extra := Extra) pc blWord ∗
          regsOwnAt tid rb ∗
          mtPtsToUninit (rb.sp - BitVec.ofNat 64 cap) cap ∗
          rw.preProp ∗
          ownMtFrag ro.frag ∗
          erasedTrace ∗
          exclMonAt tid r0) ⊢
      wpModeStop (Extra := Extra) m Program.pureMem stop tid E pc := by
  let rbCall : MachineRegs := { rb with x30 := pc + 4#64 }
  have heval : AtomSep.evalPureInstr? pc (.bl (entryPc - pc)) rb = some (entryPc, rbCall) := by
    have hpc_eq : pc + (entryPc - pc) = entryPc := by bv_omega
    have hwr : rb.writeReg64 Reg.lr (pc + 4#64) = rbCall := rfl
    simp [AtomSep.evalPureInstr?, hpc_eq, hwr]
  have hbl := wpOneStep_evalPure (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpModeStop m Program.pureMem stop) (tid := tid) (E := E) halign hdec rfl heval
  have hdup_cw : codeWord (Extra := Extra) pc blWord ⊢
      iprop(codeWord pc blWord ∗ codeWord pc blWord) :=
    Iris.BI.persistent_sep_dup_mp
  have hdup_tr : erasedTrace (Extra := Extra) ⊢
      iprop(erasedTrace ∗ erasedTrace) :=
    Iris.BI.persistent_sep_dup_mp
  refine wpModeStop_step_run hbl (R := iprop(F ∗ codeWord (Extra := Extra) pc blWord ∗
      mtPtsToUninit (rb.sp - BitVec.ofNat 64 cap) cap ∗ rw.preProp ∗ ownMtFrag ro.frag ∗
      erasedTrace ∗ exclMonAt tid r0)) ?_ ?_
  · refine (sep_mono .rfl (sep_mono hdup_cw (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono hdup_tr .rfl))))))).trans ?_
    exact entails_of_eq_u (by ac_rfl)
  · have hcall := abiCallOk_ground_to_wpModeStop (Extra := Extra) (m := m) (stop := stop)
      (tid := tid) (E := E) (entryPc := entryPc) (rb := rbCall) (cap := cap)
      (rw := rw) (ro := ro) (F := iprop(F ∗ codeWord (Extra := Extra) pc blWord))
      (ctx := ctx) (spec := spec) (flavor := flavor) (r0 := r0)
      hsp hcap_need hcap_le hctx hpre hok
      (fun sf h_post hsf_run hsf_cs hsf_match hsf_holds => by
        have hcs' : CalleeSavedPreservedFor flavor rb (MachineRegs.ofState sf) :=
          (AtomSep.calleeSavedPreservedFor_with_x30_left flavor rb (MachineRegs.ofState sf) (pc + 4#64)).mp hsf_cs
        have hre_out :
            Iris.BI.Entails
              iprop((F ∗ codeWord (Extra := Extra) pc blWord) ∗
                    regsOwnAt tid (MachineRegs.ofState sf) ∗
                    mtPtsToUninit (rbCall.sp - BitVec.ofNat 64 cap) cap ∗
                    rw.postProp sf.mem ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid none)
              iprop(F ∗
                    codeWord pc blWord ∗
                    regsOwnAt tid (MachineRegs.ofState sf) ∗
                    mtPtsToUninit (rb.sp - BitVec.ofNat 64 cap) cap ∗
                    rw.postProp sf.mem ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid none) :=
          entails_of_eq_u (by dsimp only [rbCall]; ac_rfl)
        exact hre_out.trans (hcont sf h_post hsf_run hcs' hsf_match hsf_holds))
    have hre_in :
        Iris.BI.Entails
          iprop(regsOwnAt (Extra := Extra) tid rbCall ∗
                F ∗ codeWord pc blWord ∗
                mtPtsToUninit (rb.sp - BitVec.ofNat 64 cap) cap ∗
                rw.preProp ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid r0)
          iprop((F ∗ codeWord pc blWord) ∗
                regsOwnAt tid rbCall ∗
                mtPtsToUninit (rbCall.sp - BitVec.ofNat 64 cap) cap ∗
                rw.preProp ∗ ownMtFrag ro.frag ∗ erasedTrace ∗ exclMonAt tid r0) :=
      entails_of_eq_u (by dsimp only [rbCall]; ac_rfl)
    exact hre_in.trans hcall

/-- Wand-continuation corollary of `mtWpU_bl_abiCallOk_ground` for IPM callers:
    instantiates the arbitrary frame `F` with the universal continuation wand so callers can
    apply the call rule directly without naming `F` and introduce post-state resources with
    standard IPM wand introduction. -/
theorem mtWpU_bl_abiCallOk_wand {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc entryPc : BitVec 64} {blWord : BitVec 32} {rb : MachineRegs}
    {cap : Nat} {rw : MtRwFrame Extra} {ro : MtRoFrame}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    [SepNoStop (spec.pre { rb with x30 := pc + 4#64 })]
    [∀ rb', SepNoStop (spec.post { rb with x30 := pc + 4#64 } rb')]
    {r0 : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode blWord = some (.bl (entryPc - pc)))
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap_need : spec.stackNeed ≤ cap)
    (hcap_le : cap ≤ rb.sp.toNat)
    (hctx : ∀ mem, ro.MinMemOk mem → memPool mem ro.roDom ⊢ |==> ctx)
    (hpre : ∀ mem, rw.MinMemOk mem → ro.MinMemOk mem →
      (memPool mem rw.dom ∗ memPool mem ro.roDom) ⊢ |==> spec.pre { rb with x30 := pc + 4#64 })
    (hok : AbiCallOk (fun _ => False) entryPc ctx spec flavor) :
    iprop(codeWord (Extra := Extra) pc blWord ∗
          regsOwnAt tid rb ∗
          mtPtsToUninit (rb.sp - BitVec.ofNat 64 cap) cap ∗
          rw.preProp ∗
          ownMtFrag ro.frag ∗
          erasedTrace ∗
          exclMonAt tid r0 ∗
          (∀ (sf : Arm64.State) (h_post : GroundHeap),
            ⌜sf.status = .Running ∧
             CalleeSavedPreservedFor flavor rb (MachineRegs.ofState sf) ∧
             h_post.Matches sf.mem ∧
             GroundHoldsAt sf h_post (spec.post { rb with x30 := pc + 4#64 } (MachineRegs.ofState sf))⌝ -∗
            codeWord (Extra := Extra) pc blWord -∗
            regsOwnAt tid (MachineRegs.ofState sf) -∗
            mtPtsToUninit (rb.sp - BitVec.ofNat 64 cap) cap -∗
            rw.postProp sf.mem -∗
            ownMtFrag ro.frag -∗
            erasedTrace -∗
            exclMonAt tid none -∗
            wpModeStop (Extra := Extra) m Program.pureMem stop tid E (pc + 4#64))) ⊢
      wpModeStop (Extra := Extra) m Program.pureMem stop tid E pc := by
  let K : MtIPropFor Extra :=
    iprop(∀ (sf : Arm64.State) (h_post : GroundHeap),
      ⌜sf.status = .Running ∧
       CalleeSavedPreservedFor flavor rb (MachineRegs.ofState sf) ∧
       h_post.Matches sf.mem ∧
       GroundHoldsAt sf h_post (spec.post { rb with x30 := pc + 4#64 } (MachineRegs.ofState sf))⌝ -∗
      codeWord (Extra := Extra) pc blWord -∗
      regsOwnAt tid (MachineRegs.ofState sf) -∗
      mtPtsToUninit (rb.sp - BitVec.ofNat 64 cap) cap -∗
      rw.postProp sf.mem -∗
      ownMtFrag ro.frag -∗
      erasedTrace -∗
      exclMonAt tid none -∗
      wpModeStop (Extra := Extra) m Program.pureMem stop tid E (pc + 4#64))
  have hcall := mtWpU_bl_abiCallOk_ground (Extra := Extra) (m := m) (stop := stop)
    (tid := tid) (E := E) (pc := pc) (entryPc := entryPc) (blWord := blWord) (rb := rb)
    (cap := cap) (rw := rw) (ro := ro) (F := K)
    (ctx := ctx) (spec := spec) (flavor := flavor) (r0 := r0)
    halign hdec hsp hcap_need hcap_le hctx hpre hok
    (fun sf h_post hsf_run hsf_cs hsf_match hsf_holds => by
      have h0 : K ⊢
          iprop(codeWord (Extra := Extra) pc blWord -∗
                regsOwnAt tid (MachineRegs.ofState sf) -∗
                mtPtsToUninit (rb.sp - BitVec.ofNat 64 cap) cap -∗
                rw.postProp sf.mem -∗
                ownMtFrag ro.frag -∗
                erasedTrace -∗
                exclMonAt tid none -∗
                wpModeStop (Extra := Extra) m Program.pureMem stop tid E (pc + 4#64)) :=
        (forall_elim sf).trans ((forall_elim h_post).trans
          (sep_emp.mpr.trans ((sep_mono .rfl (pure_intro ⟨hsf_run, hsf_cs, hsf_match, hsf_holds⟩)).trans (wand_elim .rfl))))
      refine (sep_mono h0 .rfl).trans ?_
      refine sep_assoc.mpr.trans ((sep_mono (wand_elim .rfl) .rfl).trans ?_)
      refine sep_assoc.mpr.trans ((sep_mono (wand_elim .rfl) .rfl).trans ?_)
      refine sep_assoc.mpr.trans ((sep_mono (wand_elim .rfl) .rfl).trans ?_)
      refine sep_assoc.mpr.trans ((sep_mono (wand_elim .rfl) .rfl).trans ?_)
      refine sep_assoc.mpr.trans ((sep_mono (wand_elim .rfl) .rfl).trans ?_)
      refine sep_assoc.mpr.trans ((sep_mono (wand_elim .rfl) .rfl).trans ?_)
      exact wand_elim .rfl)
  exact (entails_of_eq_u (by dsimp only [K]; ac_rfl)).trans hcall

/-- Lift a V2/V5 `FnSpecAt` contract directly into `wpModeStop m` at `entryPc` via
    `abiCallOk_of_fnSpecAt`, preserving an arbitrary Iris frame `{F : MtIPropFor Extra}`. -/
theorem fnSpecAt_ground_to_wpModeStop {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {entryPc : BitVec 64} {rb : MachineRegs}
    {cap : Nat} {rw : MtRwFrame Extra} {ro : MtRoFrame}
    {F : MtIPropFor Extra}
    {ctx : SepProp} [AtomSep.SepPersistent ctx] {spec : CallSpec}
    [SepNoStop (spec.toAbiSpec.pre rb)] [∀ rb', SepNoStop (spec.toAbiSpec.post rb rb')]
    {r0 : ExclRes}
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap_need : spec.sig.stackNeed ≤ cap)
    (hcap_le : cap ≤ rb.sp.toNat)
    (hctx : ∀ mem, ro.MinMemOk mem → memPool mem ro.roDom ⊢ |==> ctx)
    (hpre : ∀ mem, rw.MinMemOk mem → ro.MinMemOk mem →
      (memPool mem rw.dom ∗ memPool mem ro.roDom) ⊢ |==> spec.toAbiSpec.pre rb)
    (hfn : ctx ⊢ FnSpecAt (fun _ => False) entryPc spec)
    (hcont : ∀ (sf : Arm64.State) (h_post : GroundHeap),
      sf.status = .Running →
      CalleeSavedPreservedFor spec.sig.flavor rb (MachineRegs.ofState sf) →
      h_post.Matches sf.mem →
      GroundHoldsAt sf h_post (spec.toAbiSpec.post rb (MachineRegs.ofState sf)) →
      iprop(F ∗
            regsOwnAt (Extra := Extra) tid (MachineRegs.ofState sf) ∗
            mtPtsToUninit (rb.sp - BitVec.ofNat 64 cap) cap ∗
            rw.postProp sf.mem ∗
            ownMtFrag ro.frag ∗
            erasedTrace ∗
            exclMonAt tid none) ⊢
        wpModeStop (Extra := Extra) m Program.pureMem stop tid E rb.x30) :
    iprop(F ∗
          regsOwnAt (Extra := Extra) tid rb ∗
          mtPtsToUninit (rb.sp - BitVec.ofNat 64 cap) cap ∗
          rw.preProp ∗
          ownMtFrag ro.frag ∗
          erasedTrace ∗
          exclMonAt tid r0) ⊢
      wpModeStop (Extra := Extra) m Program.pureMem stop tid E entryPc :=
  abiCallOk_ground_to_wpModeStop (F := F) hsp hcap_need hcap_le hctx hpre
    (AtomSep.ABI.V2.abiCallOk_of_fnSpecAt hfn) hcont

/-- 1-line `BL` call rule lifting any V2/V5 `FnSpecAt` contract directly inside `wpModeStop m`,
    preserving an arbitrary Iris frame `{F : MtIPropFor Extra}`. -/
theorem mtWpU_bl_fnSpecAt_ground {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc entryPc : BitVec 64} {blWord : BitVec 32} {rb : MachineRegs}
    {cap : Nat} {rw : MtRwFrame Extra} {ro : MtRoFrame}
    {F : MtIPropFor Extra}
    {ctx : SepProp} [AtomSep.SepPersistent ctx] {spec : CallSpec}
    [SepNoStop (spec.toAbiSpec.pre { rb with x30 := pc + 4#64 })]
    [∀ rb', SepNoStop (spec.toAbiSpec.post { rb with x30 := pc + 4#64 } rb')]
    {r0 : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode blWord = some (.bl (entryPc - pc)))
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap_need : spec.sig.stackNeed ≤ cap)
    (hcap_le : cap ≤ rb.sp.toNat)
    (hctx : ∀ mem, ro.MinMemOk mem → memPool mem ro.roDom ⊢ |==> ctx)
    (hpre : ∀ mem, rw.MinMemOk mem → ro.MinMemOk mem →
      (memPool mem rw.dom ∗ memPool mem ro.roDom) ⊢ |==> spec.toAbiSpec.pre { rb with x30 := pc + 4#64 })
    (hfn : ctx ⊢ FnSpecAt (fun _ => False) entryPc spec)
    (hcont : ∀ (sf : Arm64.State) (h_post : GroundHeap),
      sf.status = .Running →
      CalleeSavedPreservedFor spec.sig.flavor rb (MachineRegs.ofState sf) →
      h_post.Matches sf.mem →
      GroundHoldsAt sf h_post (spec.toAbiSpec.post { rb with x30 := pc + 4#64 } (MachineRegs.ofState sf)) →
      iprop(F ∗
            codeWord (Extra := Extra) pc blWord ∗
            regsOwnAt tid (MachineRegs.ofState sf) ∗
            mtPtsToUninit (rb.sp - BitVec.ofNat 64 cap) cap ∗
            rw.postProp sf.mem ∗
            ownMtFrag ro.frag ∗
            erasedTrace ∗
            exclMonAt tid none) ⊢
        wpModeStop (Extra := Extra) m Program.pureMem stop tid E (pc + 4#64)) :
    iprop(F ∗
          codeWord (Extra := Extra) pc blWord ∗
          regsOwnAt tid rb ∗
          mtPtsToUninit (rb.sp - BitVec.ofNat 64 cap) cap ∗
          rw.preProp ∗
          ownMtFrag ro.frag ∗
          erasedTrace ∗
          exclMonAt tid r0) ⊢
      wpModeStop (Extra := Extra) m Program.pureMem stop tid E pc :=
  mtWpU_bl_abiCallOk_ground (F := F) halign hdec hsp hcap_need hcap_le hctx hpre
    (AtomSep.ABI.V2.abiCallOk_of_fnSpecAt hfn) hcont

/-- Wand-continuation corollary of `mtWpU_bl_fnSpecAt_ground` for IPM callers. -/
theorem mtWpU_bl_fnSpecAt_wand {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc entryPc : BitVec 64} {blWord : BitVec 32} {rb : MachineRegs}
    {cap : Nat} {rw : MtRwFrame Extra} {ro : MtRoFrame}
    {ctx : SepProp} [AtomSep.SepPersistent ctx] {spec : CallSpec}
    [SepNoStop (spec.toAbiSpec.pre { rb with x30 := pc + 4#64 })]
    [∀ rb', SepNoStop (spec.toAbiSpec.post { rb with x30 := pc + 4#64 } rb')]
    {r0 : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode blWord = some (.bl (entryPc - pc)))
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap_need : spec.sig.stackNeed ≤ cap)
    (hcap_le : cap ≤ rb.sp.toNat)
    (hctx : ∀ mem, ro.MinMemOk mem → memPool mem ro.roDom ⊢ |==> ctx)
    (hpre : ∀ mem, rw.MinMemOk mem → ro.MinMemOk mem →
      (memPool mem rw.dom ∗ memPool mem ro.roDom) ⊢ |==> spec.toAbiSpec.pre { rb with x30 := pc + 4#64 })
    (hfn : ctx ⊢ FnSpecAt (fun _ => False) entryPc spec) :
    iprop(codeWord (Extra := Extra) pc blWord ∗
          regsOwnAt tid rb ∗
          mtPtsToUninit (rb.sp - BitVec.ofNat 64 cap) cap ∗
          rw.preProp ∗
          ownMtFrag ro.frag ∗
          erasedTrace ∗
          exclMonAt tid r0 ∗
          (∀ (sf : Arm64.State) (h_post : GroundHeap),
            ⌜sf.status = .Running ∧
             CalleeSavedPreservedFor spec.sig.flavor rb (MachineRegs.ofState sf) ∧
             h_post.Matches sf.mem ∧
             GroundHoldsAt sf h_post (spec.toAbiSpec.post { rb with x30 := pc + 4#64 } (MachineRegs.ofState sf))⌝ -∗
            codeWord (Extra := Extra) pc blWord -∗
            regsOwnAt tid (MachineRegs.ofState sf) -∗
            mtPtsToUninit (rb.sp - BitVec.ofNat 64 cap) cap -∗
            rw.postProp sf.mem -∗
            ownMtFrag ro.frag -∗
            erasedTrace -∗
            exclMonAt tid none -∗
            wpModeStop (Extra := Extra) m Program.pureMem stop tid E (pc + 4#64))) ⊢
      wpModeStop (Extra := Extra) m Program.pureMem stop tid E pc :=
  mtWpU_bl_abiCallOk_wand halign hdec hsp hcap_need hcap_le hctx hpre
    (AtomSep.ABI.V2.abiCallOk_of_fnSpecAt hfn)

/-! ## 6. Inline End-to-End Smoke Test -/

/-- Smoke test exercising `mtWpU_bl_abiCallOk_ground` inside `wpStop` with:
    - a nontrivial Iris frame `F := inv N I ∗ R_frame` (persistent invariant + spatial ghost/heap),
    - a real `BL` instruction (`0x94000400#32` from `0x1000#64` to `0x2000#64`),
    - a real relocation-free `CodeAtom` (`RET = 0xd65f03c0#32`, `codeAtomIsPureSeq` by `decide`),
    - a mutable exclusive RW buffer `mtPtsToBytes dst (.own 1) rwBs`,
    - a shared fractional RO buffer `mtPtsToBytes src (.own (Qp.half 1)) roBs` (returned with its
      exact original fraction `DFrac.own (Qp.half 1)` intact), and
    - nonzero `stackNeed = 16`. -/
private example {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {N E : CoPset}
    {I R_frame : MtIPropFor Extra}
    {rb : MachineRegs} {dst src : BitVec 64} {rwBs roBs : List (BitVec 8)} {r0 : ExclRes}
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp16 : 16 ≤ rb.sp.toNat)
    (hlen_rw : rwBs.length ≤ 2 ^ 64)
    (hlen_ro : roBs.length ≤ 2 ^ 64)
    (hafter : ∀ (rb' : MachineRegs),
      CalleeSavedPreservedFor .sysv rb rb' →
      iprop(inv (Extra := Extra) N I ∗
            R_frame ∗
            codeWord (Extra := Extra) 0x1000#64 0x94000400#32 ∗
            regsOwnAt tid rb' ∗
            mtPtsToUninit (rb.sp - 16#64) 16 ∗
            mtPtsToBytes dst (.own 1) rwBs ∗
            mtCodeBytes 0x2000#64 (leBytes32 0xd65f03c0#32) ∗
            mtPtsToBytes src (.own (Qp.half 1)) roBs ∗
            erasedTrace ∗
            exclMonAt tid none) ⊢
        wpStop (Extra := Extra) Program.pureMem stop tid E 0x1004#64) :
    iprop(inv (Extra := Extra) N I ∗
          R_frame ∗
          codeWord (Extra := Extra) 0x1000#64 0x94000400#32 ∗
          regsOwnAt tid rb ∗
          mtPtsToUninit (rb.sp - 16#64) 16 ∗
          mtPtsToBytes dst (.own 1) rwBs ∗
          mtCodeBytes 0x2000#64 (leBytes32 0xd65f03c0#32) ∗
          mtPtsToBytes src (.own (Qp.half 1)) roBs ∗
          erasedTrace ∗
          exclMonAt tid r0) ⊢
      wpStop (Extra := Extra) Program.pureMem stop tid E 0x1000#64 := by
  let retAtom : CodeAtom := { id := { unit := "smoke", idx := 0 }, bytes := leBytes32 0xd65f03c0#32, align := 4, relocs := [] }
  let pl : LinkPlacement := { atomAddr := fun _ => 0x2000#64, symAddr := fun _ => 0#64, gotSlot := fun _ => 0#64 }
  have hreal : codeAtomRealizesSlice retAtom pl retAtom.bytes = true := by decide
  have hpure : codeAtomIsPureSeq retAtom = true := by decide
  let spec : AbiSpec := {
    stackNeed := 16
    pre := fun _ => ptsTo dst .full rwBs ∗ ptsTo src .discarded roBs
    post := fun _ _ => ptsTo dst .full rwBs ∗ ptsTo src .discarded roBs
  }
  have hok : AbiCallOk (fun _ => False) 0x2000#64 (CodeAtomLoaded retAtom pl) spec .sysv := by
    refine AtomSep.AbiCallOk.of_exact_stack fun rb0 _ => ?_
    have hstep_ret :
        Reaches (fun _ => False) 0x2000#64
          (codeAt 0x2000#64 (leBytes32 0xd65f03c0#32) ∗ regsOwn rb0)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ regsOwn rb0) := by
      refine AtomSep.Reaches.step_pure_instr (pc := 0x2000#64) (nextPc := rb0.x30)
        (word := 0xd65f03c0#32) (inst := .ret Reg.lr) (rb := rb0) (rb' := rb0)
        (by decide) (by decide) fun s hrun _ hrb => ?_
      have hx30 : s.readReg64 Reg.lr = rb0.x30 := by rw [← hrb]; rfl
      refine ⟨hrun, hx30, hrb, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hframed := AtomSep.Reaches.frame (StackBelow rb0.sp 16 ∗ spec.pre rb0) hstep_ret
    refine AtomSep.Reaches.conseq ?_ ?_ hframed
    · show (CodeAtomLoaded retAtom pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp spec.stackNeed ∗ spec.pre rb0) ⊢
        (codeAt 0x2000#64 (leBytes32 0xd65f03c0#32) ∗ regsOwn rb0) ∗ (StackBelow rb0.sp 16 ∗ spec.pre rb0)
      unfold CodeAtomLoaded
      rw [AtomSep.sepExists_sepConj_left]
      refine AtomSep.sepExists_elim fun sl => ?_
      rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun hr => ?_
      have hsl : sl = leBytes32 0xd65f03c0#32 := codeAtomRealizesSlice_eq_bytes_of_noRelocs rfl hr
      rw [hsl, AtomSep.sepConj_assoc]
      exact AtomSep.Entails.of_eq (by simp only [pl, spec])
    · intro pc'
      rw [AtomSep.sepConj_assoc]
      refine AtomSep.pure_sepConj_elim_left fun hpc' => ?_
      refine AtomSep.pure_sepConj_intro_left hpc' ?_
      refine AtomSep.Entails.trans ?_
        (AtomSep.sepExists_intro (fun rb' => ⌜CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp spec.stackNeed ∗ spec.post rb0 rb') rb0)
      refine AtomSep.pure_sepConj_intro_left (AtomSep.CalleeSavedPreservedFor.refl .sysv rb0) ?_
      exact AtomSep.Entails.of_eq (by simp only [spec])
  let rwFrame : MtRwFrame Extra := MtRwFrame.ptsToBytes dst rwBs hlen_rw
  let roCode : MtRoFrame := MtRoFrame.codeAtom retAtom pl retAtom.bytes hreal hpure
  let roData : MtRoFrame := MtRoFrame.ptsToBytes src (.own (Qp.half 1)) roBs hlen_ro
  let roFrame : MtRoFrame := roCode.sep roData
  have hcall := mtWpU_bl_abiCallOk_ground (Extra := Extra) (m := .div) (stop := stop)
    (tid := tid) (E := E) (pc := 0x1000#64) (entryPc := 0x2000#64) (blWord := 0x94000400#32)
    (rb := rb) (cap := 16) (rw := rwFrame) (ro := roFrame)
    (F := iprop(inv (Extra := Extra) N I ∗ R_frame))
    (ctx := CodeAtomLoaded retAtom pl) (spec := spec) (flavor := .sysv) (r0 := r0)
    (by decide) (by decide) hsp (by simp [spec]) hsp16
    (fun mem hmin =>
      AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
          simp only [roFrame, roCode, MtRoFrame.sep_roDom, ha, Bool.true_or])
        (MtRoFrame.memPool_codeAtom hreal hpure hmin.sep_left))
    (fun mem hmr hmo =>
      AtomSep.Entails.trans
        (AtomSep.sepConj_mono
          (MtRwFrame.memPool_ptsTo_full hmr)
          (AtomSep.Entails.trans (AtomSep.memPool_sub mem fun a ha => by
              simp only [roFrame, roData, MtRoFrame.sep_roDom, ha, Bool.or_true])
            (MtRoFrame.memPool_ptsTo_discarded hmo.sep_right)))
        (AtomSep.bupd_sepConj _ _))
    hok
    (fun sf h_post _ hcs _ hholds => by
      have hrb_dst : sf.mem.readBytes dst rwBs.length = rwBs :=
        groundHoldsAt_ptsTo_full_readBytes hholds
      have hre :
          Iris.BI.Entails
            iprop((inv (Extra := Extra) N I ∗ R_frame) ∗
                  codeWord (Extra := Extra) 0x1000#64 0x94000400#32 ∗
                  regsOwnAt tid (MachineRegs.ofState sf) ∗
                  mtPtsToUninit (rb.sp - 16#64) 16 ∗
                  rwFrame.postProp sf.mem ∗
                  ownMtFrag roFrame.frag ∗
                  erasedTrace ∗
                  exclMonAt tid none)
            iprop(inv (Extra := Extra) N I ∗
                  R_frame ∗
                  codeWord 0x1000#64 0x94000400#32 ∗
                  regsOwnAt tid (MachineRegs.ofState sf) ∗
                  mtPtsToUninit (rb.sp - 16#64) 16 ∗
                  mtPtsToBytes dst (.own 1) rwBs ∗
                  mtCodeBytes 0x2000#64 (leBytes32 0xd65f03c0#32) ∗
                  mtPtsToBytes src (.own (Qp.half 1)) roBs ∗
                  erasedTrace ∗
                  exclMonAt tid none) := by
        simp only [rwFrame, roFrame, roCode, roData, MtRwFrame.postProp_ptsToBytes, hrb_dst,
          MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_codeAtom, MtRoFrame.ownFrag_ptsToBytes, pl, retAtom]
        exact entails_of_eq_u (by ac_rfl)
      have hpc4 : (0x1000#64 : BitVec 64) + 4#64 = 0x1004#64 := rfl
      rw [hpc4]
      exact hre.trans (by simpa only [wpModeStop_div] using hafter (MachineRegs.ofState sf) hcs))
  have hre0 :
      Iris.BI.Entails
        iprop(inv (Extra := Extra) N I ∗
              R_frame ∗
              codeWord (Extra := Extra) 0x1000#64 0x94000400#32 ∗
              regsOwnAt tid rb ∗
              mtPtsToUninit (rb.sp - 16#64) 16 ∗
              mtPtsToBytes dst (.own 1) rwBs ∗
              mtCodeBytes 0x2000#64 (leBytes32 0xd65f03c0#32) ∗
              mtPtsToBytes src (.own (Qp.half 1)) roBs ∗
              erasedTrace ∗
              exclMonAt tid r0)
        iprop((inv (Extra := Extra) N I ∗ R_frame) ∗
              codeWord 0x1000#64 0x94000400#32 ∗
              regsOwnAt tid rb ∗
              mtPtsToUninit (rb.sp - 16#64) 16 ∗
              rwFrame.preProp ∗
              ownMtFrag roFrame.frag ∗
              erasedTrace ∗
              exclMonAt tid r0) := by
    simp only [rwFrame, roFrame, roCode, roData, MtRwFrame.preProp_ptsToBytes,
      MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_codeAtom, MtRoFrame.ownFrag_ptsToBytes, pl, retAtom]
    exact entails_of_eq_u (by ac_rfl)
  simpa only [wpModeStop_div] using hre0.trans hcall

end ProofLib.Arm64.Concurrent.Lib
