/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Object.StaticTypes

import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.BV.Decode
import ProofLib.Core.LinuxMemHelpers
import ProofLib.Arm64.Core.MtWorld
import ProofLib.Arm64.Core.MtWorldBridge
import ProofLib.Arm64.Object.ElfSlice
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater
import Iris.BI.Instances

/-!
# BI / `CodeAtom` & Memory Stepping Helpers for `fanout_crc32`

Provides:
1. BI / IPM utilities and `CodeAtom`-direct `wpStop` stepping lemmas (`pure`, `pure_lc`,
   `pure_later`, `adrpAdd` supporting both `ADRP+ADD` and `ld.lld`-relaxed `NOP+ADR`, `bl`,
   and `bl_lc`).
2. Single-step `wpStop` memory rules (`ldr64`/`str64` with `sp` support, `stp64`/`ldp64`,
   `ldrb_regOff`, `strb_regOff`, `str32_regOff`, `ldr32_postIdx`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.FanoutCrc32

open Arm64 Arm64.Process AsmCore AsmCore.Process
open AtomSep (MachineRegs MachineFrag UserVaMapped SigStateInvCore
  fragPtsTo fragPtsToUninit fragCodeAt fragRegs evalPureInstr?)
open AtomSep.MtIris
open AtomSep.ObjLink
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI

/-! ## 1. BI / IPM Utilities & `CodeAtom` Direct Stepping -/

public theorem uPred_eq_of_equiv {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by
  cases P; cases Q
  congr 1; funext n x
  exact propext ⟨h.mp n x, h.mpr n x⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc _ _ _ := uPred_eq_of_equiv sep_assoc

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm _ _ := uPred_eq_of_equiv sep_comm

private theorem entails_of_ac {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P = Q) : P ⊢ Q := by rw [h]

private theorem pure_elim_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  Entails.trans BI.sep_and (BI.pure_elim_left h)

private theorem pure_intro_sep {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (hφ : φ) (h : P ⊢ Q) : P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  Entails.trans BI.emp_sep.mpr (BI.sep_mono (BI.pure_intro hφ) h)

private theorem persist_extract_pure {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q R : MtIPropFor Extra}
    (hobs : P ⊢ ⌜φ⌝) (hcont : φ → iprop(P ∗ Q) ⊢ R) : iprop(P ∗ Q) ⊢ R := by
  have h1 : iprop(P ∗ Q) ⊢ iprop((⌜φ⌝ ∧ P) ∗ Q) :=
    BI.sep_mono_left (BI.and_intro hobs .rfl)
  have h2 : iprop((⌜φ⌝ ∧ P) ∗ Q) ⊢ iprop(⌜φ⌝ ∗ (P ∗ Q)) :=
    Entails.trans (BI.sep_mono_left BI.persistent_and_sep.mp) BI.sep_assoc.mp
  exact Entails.trans (Entails.trans h1 h2) (pure_elim_sep_l hcont)

private theorem bupd_step {Extra : Nat → Iris.GFunctor} {P A B R Q : MtIPropFor Extra}
    (hupd : A ⊢ |==> B) (hsplit : P ⊢ iprop(A ∗ R)) (hcont : iprop(B ∗ R) ⊢ |==> Q) :
    P ⊢ |==> Q :=
  hsplit.trans ((sep_mono hupd .rfl).trans (bupd_frame_right.trans ((bupd_mono hcont).trans bupd_trans)))

public theorem entails_cut {Extra : Nat → Iris.GFunctor} {A B Q : MtIPropFor Extra}
    (h : A ⊢ B) : Iris.BI.Entails (iprop(A ∗ (B -∗ Q)) : MtIPropFor Extra) Q := by
  mt_start as ⟨hA, hK⟩; mt_apply hK; mt_apply h; mt_exact hA

public theorem intro_pure_hyp {Extra : Nat → Iris.GFunctor} {φ : Prop} (hφ : φ)
    {Q : MtIPropFor Extra} : Iris.BI.Entails (iprop(⌜φ⌝ -∗ Q) : MtIPropFor Extra) Q := by
  mt_start as hK; mt_apply hK; mt_pure; exact hφ

public theorem pure_observe {Extra : Nat → Iris.GFunctor} {A Q : MtIPropFor Extra} {φ : Prop}
    (h : A ⊢ ⌜φ⌝) : Iris.BI.Entails (iprop(A ∗ (∀ (_ : φ), A -∗ Q)) : MtIPropFor Extra) Q := by
  refine (sep_mono (and_intro h .rfl) .rfl).trans ?_
  refine (sep_mono persistent_and_sep.mp .rfl).trans ?_
  refine sep_assoc.mp.trans (pure_elim_sep_l fun hφ => ?_)
  mt_start as ⟨hA, hK⟩; mt_specialize hK with %hφ hA; mt_exact hK

public theorem coreId_atTid_fragCodeAt (addr : BitVec 64) (bs : List (BitVec 8)) :
    Iris.ORA.CoreId (atTid mainTid (AtomSep.fragCodeAt addr bs)) := by
  refine ⟨congrArg some (MtMachineFrag.ext ?_ ?_ rfl rfl rfl rfl)⟩
  · funext t
    change Iris.ORA.core (if t == mainTid then toThreadCpu (AtomSep.fragCodeAt addr bs) else {}) =
      if t == mainTid then toThreadCpu (AtomSep.fragCodeAt addr bs) else {}
    split <;> exact ThreadCpuFrag.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · refine AtomSep.LinuxMemFrag.ext rfl (funext fun a => ?_) rfl
    change Iris.ORA.core ((AtomSep.fragCodeAtCore (Regs := MachineRegs) addr bs).codeMem a) =
      (AtomSep.fragCodeAtCore (Regs := MachineRegs) addr bs).codeMem a
    cases (AtomSep.fragCodeAtCore (Regs := MachineRegs) addr bs).codeMem a <;> rfl

public instance instPersistentFragCodeAt {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    Persistent (ownMtFrag (Extra := Extra) (atTid mainTid (AtomSep.fragCodeAt addr bs))) := by
  haveI := coreId_atTid_fragCodeAt addr bs
  exact instPersistentOwnMtFragCoreId _

private theorem wpStop_step_one {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64} {A B : MtIPropFor Extra}
    (hstep : A ⊢ wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc
      (fun tn => iprop(⌜tn = .runnable pc'⌝ ∗ B))) :
    Iris.BI.Entails
      iprop((A : MtIPropFor Extra) ∗
            BIBase.later iprop((£ 1 : MtIPropFor Extra) -∗ B -∗ wpStop prog stop tid E pc'))
      (wpStop prog stop tid E pc) := by
  refine emp_sep.mpr.trans ((sep_mono (wpStop_step_later_ipm hstep) .rfl).trans ?_)
  mt_start as ⟨hStep, ⟨hA, hK⟩⟩
  mt_specialize hStep with hA hK
  mt_exact hStep

public theorem wpStop_pure_step {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64} {word : BitVec 32} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb')) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E pc := by
  mt_start as ⟨#hCw, ⟨#hEr, ⟨hR, hK⟩⟩⟩
  have h1 := wpOneStep_evalPureWord (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpStop prog stop) (tid := tid) (E := E) (pc := pc) (pc' := pc')
    (word := word) (rb := rb) (rb' := rb') halign heval
  mt_apply (wpStop_step_one h1)
  mt_splitl [hR]; · mt_frame
  mt_modintro; mt_intro _ hR'
  mt_specialize hK with hR'; mt_exact hK

public theorem wpStop_pure_step_lc {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64} {word : BitVec 32} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb')) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E pc := by
  mt_start as ⟨#hCw, ⟨#hEr, ⟨hR, hK⟩⟩⟩
  have h1 := wpOneStep_evalPureWord (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpStop prog stop) (tid := tid) (E := E) (pc := pc) (pc' := pc')
    (word := word) (rb := rb) (rb' := rb') halign heval
  mt_apply (wpStop_step_one h1)
  mt_splitl [hR]; · mt_frame
  mt_modintro; mt_intro hLc hR'
  mt_specialize hK with hLc hR'; mt_exact hK

private theorem leBytes32_word32OfBytesLE4 (b0 b1 b2 b3 : BitVec 8) :
    leBytes32 (Arm64.word32OfBytesLE [b0, b1, b2, b3] 0) = [b0, b1, b2, b3] := by
  have hget : Arm64.word32OfBytesLE [b0, b1, b2, b3] 0 = b3 ++ b2 ++ b1 ++ b0 := rfl
  rw [hget]
  unfold leBytes32
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add, hi,
      decide_true, Bool.true_and, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : ¬ (8 + i < 8) := by omega
    have h3 : 8 + i - 8 = i := by omega
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, h1, h3,
      decide_true, Bool.true_and, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : ¬ (16 + i < 8) := by omega
    have h2 : ¬ (16 + i - 8 < 8) := by omega
    have h4 : 16 + i - 8 - 8 = i := by omega
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, h1, h2, h4,
      decide_true, Bool.true_and, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : ¬ (24 + i < 8) := by omega
    have h2 : ¬ (24 + i - 8 < 8) := by omega
    have h3 : ¬ (24 + i - 8 - 8 < 8) := by omega
    have h4 : 24 + i - 8 - 8 - 8 = i := by omega
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, h1, h2, h3, h4,
      decide_true, Bool.true_and, ↓reduceIte]

private theorem drop_take4_eq_leBytes32 {bs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (hfit : off + 4 ≤ bs.length) (hw : Arm64.word32OfBytesLE bs off = w) :
    (bs.drop off).take 4 = leBytes32 w := by
  have hlen : ((bs.drop off).take 4).length = 4 := by simp [List.length_take, List.length_drop]; omega
  rw [← hw]
  have htake : (bs.drop off).take 4 =
      [bs[off]'(by omega), bs[off + 1]'(by omega), bs[off + 2]'(by omega), bs[off + 3]'(by omega)] := by
    refine List.ext_getElem (by simpa using hlen) fun i hi1 hi2 => ?_
    simp only [List.getElem_take, List.getElem_drop]
    match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | 3 => simp
  have hw4 : Arm64.word32OfBytesLE bs off =
      Arm64.word32OfBytesLE
        [bs[off]'(by omega), bs[off + 1]'(by omega), bs[off + 2]'(by omega), bs[off + 3]'(by omega)] 0 := by
    unfold Arm64.word32OfBytesLE
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : off < bs.length),
      List.getElem?_eq_getElem (by omega : off + 1 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 2 < bs.length),
      List.getElem?_eq_getElem (by omega : off + 3 < bs.length)]
  rw [htake, hw4]
  exact (leBytes32_word32OfBytesLE4 _ _ _ _).symm

public theorem codeWord_of_codeAtom_word {Extra : Nat → Iris.GFunctor}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hfit : off + 4 ≤ atom.bytes.length)
    (hw : Arm64.word32OfBytesLE slice off = w) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ⊢
      codeWord (pl.atomAddr atom.id + BitVec.ofNat 64 off) w := by
  obtain ⟨_, hlen_eq, _, hbound, _⟩ := codeAtomRealizesSlice_bounds hreal
  exact codeWord_of_fragCodeAt_offset (by omega) (by omega)
    (drop_take4_eq_leBytes32 (by omega) hw)

public theorem codeWord_of_codeAtom_noReloc {Extra : Nat → Iris.GFunctor}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hoff_align : off % 4 = 0)
    (hfit : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (hw : Arm64.word32OfBytesLE atom.bytes off = w) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ⊢
      codeWord (pl.atomAddr atom.id + BitVec.ofNat 64 off) w := by
  have hno := codeAtomRealizesSlice_noReloc hreal hoff_align hfit hnone
  exact codeWord_of_codeAtom_word hreal hfit (hno.trans hw)

public theorem mod4_atom_off {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign_atom : atom.align % 4 = 0) (hoff : off % 4 = 0) :
    (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 := by
  obtain ⟨_, _, hal, _, _⟩ := codeAtomRealizesSlice_bounds hreal
  have hbase4 : (pl.atomAddr atom.id).toNat % 4 = 0 := by
    have h4dvd : 4 ∣ Nat.max atom.align 4 := by
      rw [Nat.dvd_iff_mod_eq_zero]; simp only [Nat.max_def]; split <;> omega
    exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans h4dvd (Nat.dvd_iff_mod_eq_zero.mpr hal))
  have h1 : (BitVec.ofNat 64 off).toNat % 4 = 0 := by
    rw [BitVec.toNat_ofNat]
    have h4 : 4 ∣ 2 ^ 64 := by decide
    have := Nat.mod_mod_of_dvd off h4
    omega
  exact mod4_add hbase4 h1

public theorem wpStop_codeAtom_pure {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {w : BitVec 32} {pc' : BitVec 64} {rb rb' : MachineRegs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign_atom : atom.align % 4 = 0)
    (hoff_align : off % 4 = 0)
    (hfit : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (heval : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off) w rb = some (pc', rb')) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 off) := by
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, hK⟩⟩⟩
  mt_apply (entails_cut (codeWord_of_codeAtom_noReloc hreal hoff_align hfit hnone hw))
  mt_splitl []; · mt_exact hCode
  mt_intro #hCw
  mt_apply (wpStop_pure_step (mod4_atom_off hreal halign_atom hoff_align) heval)
  mt_frame

public theorem wpStop_codeAtom_pure_lc {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {w : BitVec 32} {pc' : BitVec 64} {rb rb' : MachineRegs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign_atom : atom.align % 4 = 0)
    (hoff_align : off % 4 = 0)
    (hfit : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (heval : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off) w rb = some (pc', rb')) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 off) := by
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, hK⟩⟩⟩
  mt_apply (entails_cut (codeWord_of_codeAtom_noReloc hreal hoff_align hfit hnone hw))
  mt_splitl []; · mt_exact hCode
  mt_intro #hCw
  mt_apply (wpStop_pure_step_lc (mod4_atom_off hreal halign_atom hoff_align) heval)
  mt_frame

public theorem wpStop_codeAtom_pure_later {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {w : BitVec 32} {pc' : BitVec 64} {rb rb' : MachineRegs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign_atom : atom.align % 4 = 0)
    (hoff_al : off % 4 = 0)
    (hfit : off + 4 ≤ atom.bytes.length)
    (hnorel : relocSiteAt atom.relocs off = none)
    (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (heval : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off) w rb = some (pc', rb')) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          BIBase.later iprop((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 off) := by
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, hK⟩⟩⟩
  mt_apply (entails_cut (codeWord_of_codeAtom_noReloc hreal hoff_al hfit hnorel hw))
  mt_splitl []; · mt_exact hCode
  mt_intro #hCw
  have hal : (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 :=
    mod4_atom_off hreal halign_atom hoff_al
  mt_apply (entails_cut (ProofLib.Arm64.Concurrent.Lib.Ipm.wpStop_step_pure_later_ipm
    (Extra := Extra) (prog := prog) (stop := stop) (tid := tid) (E := E) hal heval))
  mt_splitl []; · mt_frame
  mt_intro hStep
  mt_specialize hStep with hCw hR hEr hK
  mt_exact hStep

public theorem evalPureWord?_of_dec {pc pc' : BitVec 64} {w : BitVec 32}
    {inst : Arm64.Instr} {rb rb' : MachineRegs}
    (hdec : Arm64.decode w = some inst)
    (hpure : ProofLib.Arm64.Concurrent.Lib.isPureRegInstr inst = true)
    (heval : AtomSep.evalPureInstr? pc inst rb = some (pc', rb')) :
    evalPureWord? pc w rb = some (pc', rb') := by
  simp [evalPureWord?, hdec, hpure, heval]

private theorem readReg64_writeReg64_same (rb : MachineRegs) (reg : Reg) (v : BitVec 64)
    (hsp : reg ≠ .sp) (hxzr : reg ≠ .xzr) (h31 : reg ≠ .gpr 31#5) :
    (rb.writeReg64 reg v).readReg64 reg = v := by
  cases reg with
  | gpr idx =>
    rcases idx with ⟨⟨n, hn⟩⟩
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 => rfl
    | 31 => exact absurd (show Reg.gpr ⟨⟨31, hn⟩⟩ = .gpr 31#5 from rfl) h31
    | _ + 32 => omega
  | sp => exact absurd rfl hsp
  | xzr => exact absurd rfl hxzr

private theorem writeReg64_writeReg64_same (rb : MachineRegs) (reg : Reg) (v1 v2 : BitVec 64)
    (hsp : reg ≠ .sp) (hxzr : reg ≠ .xzr) :
    (rb.writeReg64 reg v1).writeReg64 reg v2 = rb.writeReg64 reg v2 := by
  cases reg with
  | gpr idx =>
    rcases idx with ⟨⟨n, hn⟩⟩
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 => rfl
    | 31 => rfl
    | _ + 32 => omega
  | sp => exact absurd rfl hsp
  | xzr => exact absurd rfl hxzr

/-- Step a 2-instruction `ADRP + ADD` (or `ld.lld`-relaxed `NOP + ADR`) relocation pair directly
    from `fragCodeAt`, setting `reg := pl.resolveTarget r1.target r1.addend`. -/
public theorem wpStop_codeAtom_adrpAdd {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {rd : BitVec 32} {r1 : RelocSite} {reg : Reg} {target : BitVec 64}
    {rb : MachineRegs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign_atom : atom.align % 4 = 0)
    (hpair : relaxableAdrpAddAt atom off = some (rd, r1))
    (hw0_mask : Arm64.word32OfBytesLE atom.bytes off &&& 0x9f000000#32 = 0x90000000#32)
    (hw1_mask : Arm64.word32OfBytesLE atom.bytes (off + 4) &&& 0xffc00000#32 = 0x91000000#32)
    (hreg_adrp : Reg.fromZRBits ((Arm64.word32OfBytesLE atom.bytes off).extractLsb' 0 5) = reg)
    (hreg_add_d : Reg.fromSPBits ((Arm64.word32OfBytesLE atom.bytes (off + 4)).extractLsb' 0 5) = reg)
    (hreg_add_n : Reg.fromSPBits ((Arm64.word32OfBytesLE atom.bytes (off + 4)).extractLsb' 5 5) = reg)
    (hreg_adr : Reg.fromZRBits ((adrTemplate rd).extractLsb' 0 5) = reg)
    (hreg_ne_sp : reg ≠ .sp) (hreg_ne_xzr : reg ≠ .xzr) (hreg_ne_31 : reg ≠ .gpr 31#5)
    (htarget : pl.resolveTarget r1.target r1.addend = target) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid (rb.writeReg64 reg target) -∗
            wpStop prog stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8)))) ⊢
      wpStop prog stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 off) := by
  obtain ⟨hoff_al, hfit8, hcases⟩ := codeAtomRealizesSlice_adrpAdd hreal hpair
  rw [htarget] at hcases
  have hal0 : (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 :=
    mod4_atom_off hreal halign_atom hoff_al
  have hpc4 : pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64 =
      pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hpc8 : pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) + 4#64 =
      pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hal4 : (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4)).toNat % 4 = 0 :=
    mod4_atom_off hreal halign_atom (by omega)
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, hK⟩⟩⟩
  mt_apply (entails_cut (codeWord_of_codeAtom_word (off := off) hreal (by omega) rfl))
  mt_splitl []; · mt_exact hCode
  mt_intro #hCw0
  mt_apply (entails_cut (codeWord_of_codeAtom_word (off := off + 4) hreal (by omega) rfl))
  mt_splitl []; · mt_exact hCode
  mt_intro #hCw1
  rcases hcases with ⟨hadrp, hw0_eq, hw1_eq⟩ | ⟨hadr, hw0_eq, hw1_eq⟩
  · obtain ⟨i0, hd0, hev0⟩ := AtomSep.decode_adrpWord_eval
      (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off) (target := target) rb hw0_mask hadrp
    obtain ⟨i1, hd1, hev1⟩ := AtomSep.decode_addLo12Word_eval
      (pc := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
      (target := target) (rb.writeReg64 reg (Arm64.Obj.pageOf target)) hw1_mask
    rw [hreg_adrp, hpc4] at hev0
    have hpage_lo : Arm64.Obj.pageOf target + (target &&& 0xfff#64) = target :=
      AtomSep.pageOf_add_lo12Of target
    rw [hreg_add_d, hreg_add_n,
        readReg64_writeReg64_same rb reg _ hreg_ne_sp hreg_ne_xzr hreg_ne_31,
        hpage_lo,
        writeReg64_writeReg64_same rb reg _ _ hreg_ne_sp hreg_ne_xzr, hpc8] at hev1
    have hepw0 : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (Arm64.word32OfBytesLE slice off) rb =
        some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4),
              rb.writeReg64 reg (Arm64.Obj.pageOf target)) := by
      dsimp only [evalPureWord?]; rw [hw0_eq, hd0]
      have hpure0 : ProofLib.Arm64.Concurrent.Lib.isPureRegInstr i0 = true := by
        have := AtomSep.decode_adrpWord (pc := pl.atomAddr atom.id + BitVec.ofNat 64 off)
          (target := target) hw0_mask hadrp
        rw [this] at hd0; cases hd0; rfl
      simpa [hpure0] using hev0
    have hepw1 : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (Arm64.word32OfBytesLE slice (off + 4)) (rb.writeReg64 reg (Arm64.Obj.pageOf target)) =
        some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8), rb.writeReg64 reg target) := by
      dsimp only [evalPureWord?]; rw [hw1_eq, hd1]
      have hpure1 : ProofLib.Arm64.Concurrent.Lib.isPureRegInstr i1 = true := by
        have := AtomSep.decode_addLo12Word (target := target) hw1_mask
        rw [this] at hd1; cases hd1; rfl
      simpa [hpure1] using hev1
    mt_apply (wpStop_pure_step hal0 hepw0); mt_frame; mt_intro hR
    mt_apply (wpStop_pure_step hal4 hepw1); mt_frame
  · rw [hpc4] at hadr hw1_eq
    have hepw0 : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (Arm64.word32OfBytesLE slice off) rb =
        some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4), rb) := by
      dsimp only [evalPureWord?]; rw [hw0_eq, AtomSep.decode_nopWord, ← hpc4]; rfl
    have hmask_adr : adrTemplate rd &&& 0x9f000000#32 = 0x10000000#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [adrTemplate, BitVec.getLsbD_and, BitVec.getLsbD_or]
      have h1 : (0x9f000000#32 : BitVec 32).getLsbD i =
          (decide (i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 31)) := by
        revert i; decide
      have h2 : (0x10000000#32 : BitVec 32).getLsbD i = (decide (i = 28)) := by
        revert i; decide
      have h3 : (0x1f#32 : BitVec 32).getLsbD i = (decide (i < 5)) := by
        revert i; decide
      rw [h1, h2, h3]
      rcases (by omega : i < 5 ∨ i = 28 ∨ (¬ (i < 5) ∧ i ≠ 28)) with hlt | rfl | ⟨hlt, h28⟩
      · have hnot1 : ¬ (i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 31) := by omega
        have hnot2 : i ≠ 28 := by omega
        rw [decide_eq_false hnot1, decide_eq_false hnot2, Bool.and_false]
      · simp
      · rw [decide_eq_false hlt, decide_eq_false h28]
        simp only [Bool.and_false, Bool.or_false, Bool.false_and]
    obtain ⟨i1, hd1, hev1⟩ := AtomSep.decode_adrWord_eval
      (pc := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4)) (target := target) rb hmask_adr hadr
    rw [hreg_adr, hpc8] at hev1
    have hepw1 : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (Arm64.word32OfBytesLE slice (off + 4)) rb =
        some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8), rb.writeReg64 reg target) := by
      dsimp only [evalPureWord?]; rw [hw1_eq, hd1]
      have hpure1 : ProofLib.Arm64.Concurrent.Lib.isPureRegInstr i1 = true := by
        have := AtomSep.decode_adrWord (pc := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
          (target := target) hmask_adr hadr
        rw [this] at hd1; cases hd1; rfl
      simpa [hpure1] using hev1
    mt_apply (wpStop_pure_step hal0 hepw0); mt_frame; mt_intro hR
    mt_apply (wpStop_pure_step hal4 hepw1); mt_frame

/-- Step a `BL sym` relocation directly from `fragCodeAt`. -/
public theorem wpStop_codeAtom_bl {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {sym : String} {dest : BitVec 64} {rb : MachineRegs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign_atom : atom.align % 4 = 0)
    (hrel : relocSiteAt atom.relocs off =
      some { offset := off, kind := .call26, target := .sym sym false, addend := 0 })
    (hnot_pair : isInRelaxablePair atom off = false)
    (hw0 : Arm64.word32OfBytesLE atom.bytes off = 0x94000000#32)
    (hdef : pl.isUndefWeakTarget (.sym sym false) = false)
    (hven : pl.veneerAt atom.id off = none)
    (hdest : pl.symAddr sym = dest) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid { rb with x30 := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) } -∗
            wpStop prog stop tid E dest)) ⊢
      wpStop prog stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 off) := by
  obtain ⟨hoff_al, hfit, hsingle, _⟩ := codeAtomRealizesSlice_singleReloc hreal hrel hnot_pair
  simp only [singleRelocRealizesWord, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hdef, Bool.false_eq_true, ↓reduceIte,
    hven, Option.getD_none, hw0, hdest, Bool.and_eq_true, beq_iff_eq] at hsingle
  have hbr : Arm64.Obj.BranchInRange (pl.atomAddr atom.id + BitVec.ofNat 64 off) dest :=
    (AtomSep.ObjLink.branchInRangeBV_iff _ _).mp hsingle.1
  have hpc4 : pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64 =
      pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hepw : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (Arm64.word32OfBytesLE slice off) rb =
      some (dest, { rb with x30 := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) }) := by
    dsimp only [evalPureWord?]
    rw [hsingle.2, AtomSep.decode_branchWord_bl (by decide) hbr]
    simp [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.writeReg64, MachineRegs.writeGpr,
      hpc4, show pl.atomAddr atom.id + BitVec.ofNat 64 off + (dest - (pl.atomAddr atom.id + BitVec.ofNat 64 off)) = dest by bv_omega]
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, hK⟩⟩⟩
  mt_apply (entails_cut (codeWord_of_codeAtom_word (off := off) hreal hfit rfl))
  mt_splitl []; · mt_exact hCode
  mt_intro #hCw
  mt_apply (wpStop_pure_step (mod4_atom_off hreal halign_atom hoff_al) hepw)
  mt_frame

/-- Step a `BL` relocation directly from `fragCodeAt` while minting one later credit `£ 1`. -/
public theorem wpStop_codeAtom_bl_lc {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {r : RelocSite} {target : BitVec 64} {rb : MachineRegs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign_atom : atom.align % 4 = 0)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hkind : r.kind = .call26)
    (hnp : isInRelaxablePair atom off = false)
    (hdef : pl.isUndefWeakTarget r.target = false)
    (hnoven : pl.veneerAt atom.id off = none)
    (hw_mask : Arm64.word32OfBytesLE atom.bytes off &&& 0xfc000000#32 = 0x94000000#32)
    (htarget : pl.resolveTarget r.target r.addend = target) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          ((£ 1 : MtIPropFor Extra) -∗
            regsOwnAt tid (rb.writeReg64 .x30 (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))) -∗
            wpStop prog stop tid E target)) ⊢
      wpStop prog stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 off) := by
  obtain ⟨hoff_al, hfit, hsingle, _⟩ := codeAtomRealizesSlice_singleReloc hreal hrel hnp
  have hal : (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 :=
    mod4_atom_off hreal halign_atom hoff_al
  have hpc4 : pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64 =
      pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [singleRelocRealizesWord, hkind, hdef, Bool.false_eq_true, ↓reduceIte,
    hnoven, Option.getD_none, htarget, Bool.and_eq_true, beq_iff_eq] at hsingle
  obtain ⟨hbrBV, hw_eq⟩ := hsingle
  have hbr : Arm64.Obj.BranchInRange (pl.atomAddr atom.id + BitVec.ofNat 64 off) target :=
    (AtomSep.ObjLink.branchInRangeBV_iff _ _).mp hbrBV
  have hdec : Arm64.decode (Arm64.word32OfBytesLE slice off) =
      some (.bl (target - (pl.atomAddr atom.id + BitVec.ofNat 64 off))) := by
    rw [hw_eq]; exact AtomSep.decode_branchWord_bl hw_mask hbr
  have hepw : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (Arm64.word32OfBytesLE slice off) rb =
      some (target, rb.writeReg64 .x30 (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))) := by
    dsimp only [evalPureWord?]; rw [hdec]
    simp [ProofLib.Arm64.Concurrent.Lib.isPureRegInstr, AtomSep.evalPureInstr?,
      hpc4, show pl.atomAddr atom.id + BitVec.ofNat 64 off +
        (target - (pl.atomAddr atom.id + BitVec.ofNat 64 off)) = target by bv_omega]
  mt_start as ⟨#hCode, ⟨#hEr, ⟨hR, hK⟩⟩⟩
  mt_apply (entails_cut (codeWord_of_codeAtom_word (off := off) hreal hfit rfl))
  mt_splitl []; · mt_exact hCode
  mt_intro #hCw
  mt_apply (wpStop_pure_step_lc hal hepw)
  mt_frame

/-! ## 2. Generic Memory Single-Step Rules (`wpOneStep_*` & `wpStop_*`) -/

private theorem leBytes64_len (v : BitVec 64) : (leBytes64 v).length = 8 := rfl

private theorem read64_of_read8_leBytes64 {m : Memory} {addr : BitVec 64} {v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < 8), m.read8 (addr + BitVec.ofNat 64 i) = (leBytes64 v)[i]'hi) :
    m.read64 addr = v := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [leBytes64, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  unfold AsmCore.Mem.read64
  rw [h0, h1, h2, h3, h4, h5, h6, h7]; dsimp only
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c0 : i < 8; · simp [c0]
  by_cases c1 : i < 16; · simp [c0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  by_cases c2 : i < 24
  · simp [c0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
  by_cases c3 : i < 32
  · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
  by_cases c4 : i < 40
  · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
      show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
  by_cases c5 : i < 48
  · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
      show i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
  by_cases c6 : i < 56
  · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
      show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
  · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
      show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
      show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
      show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

private theorem checkRegSPAligned_of_sp {s : Arm64.State} {rn : Reg} {rb : MachineRegs}
    (hrb : MachineRegs.ofState s = rb) (hsp : rn = .sp → rb.sp.toNat % 16 = 0) :
    Arm64.checkRegSPAligned s rn = true := by
  by_cases h : rn = .sp
  · subst h
    have hmod : s.sp.toNat % 16 = 0 := by
      have : s.sp = rb.sp := by rw [← hrb]; rfl
      rw [this]; exact hsp rfl
    simp only [Arm64.checkRegSPAligned, CpuState.spAligned, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    have h15 : (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
    rw [BitVec.toNat_and, h15, Nat.and_two_pow_sub_one_eq_mod]
    simpa using hmod
  · exact checkRegSPAligned_of_ne_sp h

private theorem ptsToBytes_read_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr dq bs))) :
    ms.shared.mem.canRead addr bs.length = true ∧
    ∀ (i : Nat) (hi : i < bs.length),
      ms.shared.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
  have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
  have hm := hiff.2.1; rw [projectTid_atTid] at hm
  have hm' : AtomSep.MachineRelProp (ms.toThreadSingle ts)
      (fragPtsTo addr dq bs • Iris.HasUnit.unit) := by rwa [Iris.ORA.unit_right_id_L]
  have hcr := AtomSep.canRead_and_readBytes_of_fragPtsToCore AtomSep.arm64LinuxCpuView hm'
  exact ⟨by simpa [AtomSep.arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle] using hcr.2.1,
         fun i hi => hcr.2.2.2 i hi⟩

private theorem ownMtStateAuth_ptsToBytes_read {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {bs : List (BitVec 8)}
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes addr dq bs) ⊢
      ⌜ms.shared.mem.canRead addr bs.length = true ∧
       ∀ (i : Nat) (hi : i < bs.length),
         ms.shared.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi⌝ := by
  rw [ptsToBytes_eq_atTid tid]
  exact (ownMtStateAuth_frag_agree ms _).trans (BI.pure_mono fun h => ptsToBytes_read_of_mtRel hts h.2.2)

private theorem ptsToBytes_canWrite_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {bs : List (BitVec 8)} (hlen : bs.length ≤ 2 ^ 64)
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr (.own 1) bs))) :
    ms.shared.mem.canWrite addr bs.length = true := by
  have hiff := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
  have hm := hiff.2.1; rw [projectTid_atTid] at hm
  have hm' : AtomSep.MachineRelProp (ms.toThreadSingle ts)
      (fragPtsTo addr (.own 1) bs • Iris.HasUnit.unit) := by rwa [Iris.ORA.unit_right_id_L]
  have hcw := AtomSep.canWrite_of_fragPtsToUninitCore AtomSep.arm64LinuxCpuView (ptsTo_to_uninit_rel hlen hm')
  simpa [AtomSep.arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle] using hcw.2

private theorem ownMtStateAuth_ptsToBytes_canWrite {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {bs : List (BitVec 8)} (hlen : bs.length ≤ 2 ^ 64)
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes addr (.own 1) bs) ⊢
      ⌜ms.shared.mem.canWrite addr bs.length = true⌝ := by
  rw [ptsToBytes_eq_atTid tid]
  exact (ownMtStateAuth_frag_agree ms _).trans (BI.pure_mono fun h => ptsToBytes_canWrite_of_mtRel hlen hts h.2.2)

private theorem mtHwMonRel_conc_regs_applyThreadSingle_fc
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    {f f' : MachineFrag} {ff : MtMachineFrag}
    (hf_hw : f.hwMon = { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none })
    (hf'_hw : f'.hwMon = { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none })
    (hzva : s'.zvaGranule = ms.shared.zvaGranule)
    (hcache : s'.cacheLine = ms.shared.cacheLine)
    (hcpu : s'.cpu = ms.shared.cpu)
    (hhw : MtHwMonRel .conc ms (atTid tid f • ff)) :
    MtHwMonRel .conc (ms.applyThreadSingle tid ts s' newMon invOthers) (atTid tid f' • ff) := by
  have heq_excl : ∀ t, ((atTid tid f' • ff).threads t).exclMonAddr =
      ((atTid tid f • ff).threads t).exclMonAddr := fun t => by
    simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMonAddr]
    split <;> simp [hf_hw, hf'_hw]
  have heq_conc : ∀ t, ((atTid tid f' • ff).threads t).concExclMonAddr =
      ((atTid tid f • ff).threads t).concExclMonAddr := fun t => by
    simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_concExclMonAddr]
    split <;> rfl
  have hzf : (atTid tid f').zvaGranule = (atTid tid f).zvaGranule := by simp [atTid, hf_hw, hf'_hw]
  have hcf : (atTid tid f').cacheLine = (atTid tid f).cacheLine := by simp [atTid, hf_hw, hf'_hw]
  have hcpuf : (atTid tid f').cpuBits = (atTid tid f).cpuBits := by simp [atTid, hf_hw, hf'_hw]
  refine ⟨⟨fun t => by rw [heq_excl t]; exact hhw.1.1 t, fun t ts' hts' => ?_,
    fun t => by rw [heq_conc t]; exact hhw.1.2.2.1 t,
    fun t => by rw [heq_excl t, heq_conc t]; exact hhw.1.2.2.2 t⟩,
    fun ag hag => ?_, fun ag hag => ?_, fun ag hag => ?_⟩
  · rw [heq_conc t]
    by_cases ht : t = tid
    · subst t
      have hnone : ((atTid tid f • ff).threads tid).concExclMonAddr = none :=
        mtExclMonAddrConcDisjoint_conc_none_of_excl_some hhw.1.2.2.2 (by
          simp only [MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte, toThreadCpu,
            ThreadCpuFrag.op_exclMonAddr, hf_hw]
          cases (ff.threads tid).exclMonAddr <;> rfl)
      rw [hnone]; trivial
    · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hts'
      cases invOthers with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hts'
        exact hhw.1.2.1 t ts' hts'
      | true =>
        simp only [↓reduceIte] at hts'
        cases hprev : ms.threads t with
        | none => rw [hprev] at hts'; cases hts'
        | some ts0 =>
          rw [hprev] at hts'; simp only [Option.map_some, Option.some.injEq] at hts'; subst hts'
          have hrel0 := hhw.1.2.1 t ts0 hprev
          unfold ThreadState.invalidateExclMonIfChanged
          cases hm0 : ts0.exclMon with
          | none => exact exclMonAddrRelConc_none_mon (hhw.1.2.2.1 t)
          | some mon0 =>
            dsimp only
            split
            · exact exclMonAddrRelConc_none_mon (hhw.1.2.2.1 t)
            · rw [← hm0]; exact hrel0
  · have hag' : (atTid tid f • ff).zvaGranule = some ag := by
      simpa only [MtMachineFrag.op_zvaGranule, hzf] using hag
    have hsz : (ms.applyThreadSingle tid ts s' newMon invOthers).shared.zvaGranule =
        ms.shared.zvaGranule := hzva
    rw [hsz]; exact hhw.2.1 ag hag'
  · have hag' : (atTid tid f • ff).cacheLine = some ag := by
      simpa only [MtMachineFrag.op_cacheLine, hcf] using hag
    have hsc : (ms.applyThreadSingle tid ts s' newMon invOthers).shared.cacheLine =
        ms.shared.cacheLine := hcache
    rw [hsc]; exact hhw.2.2.1 ag hag'
  · have hag' : (atTid tid f • ff).cpuBits = some ag := by
      simpa only [MtMachineFrag.op_cpuBits, hcpuf] using hag
    have hsc : (ms.applyThreadSingle tid ts s' newMon invOthers).shared.cpu =
        ms.shared.cpu := hcpu
    rw [hsc]; exact hhw.2.2.2 ag hag'

private theorem mtStateAuth_update_regs_writeBytes_apply {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    {rb rb' : MachineRegs} {ea : BitVec 64} {oldBs newBs : List (BitVec 8)}
    (hts : ms.threads tid = some ts) (hva : UserVaMapped ms.shared.mem) (hsig : MtSigStateInv ms)
    (hlen_eq : oldBs.length = newBs.length) (hlen : oldBs.length ≤ 2 ^ 64)
    (hrb' : MachineRegs.ofState s' = rb') (hmem : s'.mem = ms.shared.mem.writeBytes ea newBs)
    (htpidr : s'.tpidrEl0 = ts.tpidrEl0) (hdit : s'.dit = ts.dit)
    (hos : s'.os = (ms.toThreadSingle ts).os) (hexcl : s'.exclFails.length ≤ ts.exclFails.length)
    (hicache : ∀ a, (ms.shared.icache a).rank ≤ (s'.icache a).rank := by
      intro _; exact Nat.le_refl _)
    (hfpcr : s'.fpcr = ts.fpcr := by rfl)
    (hmov : ts.sve.pendingMovprfx = none → s'.sve.pendingMovprfx = none := by intro h; exact h)
    (hzva : s'.zvaGranule = ms.shared.zvaGranule := by rfl)
    (hcache : s'.cacheLine = ms.shared.cacheLine := by rfl)
    (hcpu : s'.cpu = ms.shared.cpu := by rfl) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗
          ptsToBytes ea (.own 1) oldBs) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
                 regsOwnAt tid rb' ∗ ptsToBytes ea (.own 1) newBs) := by
  simp only [regsOwnAt_eq, ptsToBytes_eq_atTid tid]
  rw [← ownMtFrag_op (atTid tid (fragRegs rb)), ← ownMtFrag_op (atTid tid (fragRegs rb')),
      ← atTid_op, ← atTid_op]
  refine ownMtStateAuth_frag_update
    (hva' := by change UserVaMapped s'.mem; rw [hmem]; exact AtomSep.LinuxMem.writeBytes_userVaMapped hva ea newBs)
    (hsig' := mtSigStateInv_applyThreadSingle hts hsig hos)
    (hrel := fun ff _ _ hmr => ?_)
    (hnoOwn := fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
    (hdit := fun ff hd => mtDitRel_applyThreadSingle hts hdit (mtDitRel_mono_right hd))
    (hmon := fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr trivial)
    (hfpcr' := fun h => mtFpcrInv_applyThreadSingle hts h hfpcr)
    (hmov' := fun h => mtMovprfxInv_applyThreadSingle hts h (hmov (mtMovprfxInv_toThreadSingle h hts)))
    (hhw' := fun ff _ hhw => mtHwMonRel_conc_regs_applyThreadSingle_fc rfl rfl hzva hcache hcpu hhw)
  have hts_mr := (mtMachineRelProp_threadSingle_iff hts _).mp hmr
  refine mtMachineRelProp_applyThreadSingle hts (mtMachineRelProp_mono_right hmr) ?_ ?_ ?_
  · have hs := hts_mr.2.1; rw [projectTid_op, projectTid_atTid] at hs
    have hswap1 : (fragRegs rb • fragPtsTo ea (.own 1) oldBs) • projectTid tid ff =
        fragPtsTo ea (.own 1) oldBs • (fragRegs rb • projectTid tid ff) := by
      rw [Iris.ORA.comm (x := fragRegs rb), ← Iris.ORA.assoc]
    have hswap2 : fragPtsToUninit ea newBs.length • (fragRegs rb • projectTid tid ff) =
        (fragRegs rb • fragPtsToUninit ea newBs.length) • projectTid tid ff := by
      rw [Iris.ORA.assoc, Iris.ORA.comm (x := fragPtsToUninit ea _)]
    rw [hswap1] at hs
    have hu := ptsTo_to_uninit_rel hlen hs
    rw [hlen_eq, hswap2] at hu
    have hu_ef := machineRelProp_exclFails_le (ef' := s'.exclFails) hexcl hu
    exact AtomSep.machineRelPropCore_update_regs_writeBytes_uninit AtomSep.arm64LinuxCpuView
      (s := { ms.toThreadSingle ts with exclFails := s'.exclFails }) (s' := s')
      hrb' (by simpa [AtomSep.arm64LinuxCpuView, GhostMtState.toThreadSingle, MtState.toThreadSingle] using hmem)
      htpidr ⟨congrArg (·.brkStart) hos, congrArg (·.brk) hos⟩
      (congrArg (·.physMemAvail) hos) (congrArg (·.fs) hos) (congrArg (·.trace) hos)
      (congrArg (·.sigActions) hos) (congrArg (·.sigAltStack) hos) rfl hu_ef
      (congrArg (·.sigMask) hos) (congrArg (·.sigPending) hos) hicache
      (hstk := congrArg (·.isStackByte) hos)
  · simpa [atTid, projectTid, toThreadCpu, fragRegs, AtomSep.fragRegsCore, fragPtsTo,
      AtomSep.fragPtsToCore] using hts_mr.2.2.2.2.1
  · have hhw := hts_mr.2.2.2.2.2.1; rw [projectTid_op, projectTid_atTid] at hhw; exact hhw

private theorem wpOneStep_memRead {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {inst : Instr}
    {dq : DFrac} {bs : List (BitVec 8)} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hexecThread : ∀ ms tid ts, execThreadPure ms tid ts inst =
      ms.applyThreadSingle tid ts (Arm64.execInstPure inst (ms.toThreadSingle ts))
        (Arm64.execInstPure inst (ms.toThreadSingle ts)).exclMon false)
    (hexec : ∀ s : Arm64.State,
      s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb → UserVaMapped s.mem →
      s.mem.canRead ea bs.length = true →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := Arm64.execInstPure inst s
      s'.pc = pc + 4#64 ∧ s'.status = .Running ∧ MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.dit = s.dit ∧
      s'.os = s.os ∧ s'.exclFails.length ≤ s.exclFails.length ∧ s'.icache = s.icache ∧
      s'.fpcr = s.fpcr ∧ s'.sve = s.sve ∧ s'.zvaGranule = s.zvaGranule ∧
      s'.cacheLine = s.cacheLine ∧ s'.cpu = s.cpu ∧ s'.exclMon = s.exclMon)
    (hdet : ∀ s : Arm64.State, Arm64.execInstCore inst s = .det (Arm64.execInstPure inst s) := by intro _; rfl) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsToBytes ea dq bs) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb' ∗ ptsToBytes ea dq bs)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ∗
            erasedTrace ∗ regsOwnAt tid rb ∗ ptsToBytes ea dq bs ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure
    (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _) fun hagree => ?_
  have hva : UserVaMapped ms.shared.mem := hagree.1
  have hsig : MtSigStateInv ms := hagree.2.1
  have hfetch : prog.fetchState (ms.toThreadSingle ts) = some inst :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            codeWord pc word ∗ erasedTrace ∗ ptsToBytes ea dq bs ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_regs_eq hts) fun hrb_eq => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes ea dq bs) ∗
            codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_ptsToBytes_read hts) fun hread => ?_
  refine persist_extract_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  let s := ms.toThreadSingle ts
  let s' := Arm64.execInstPure inst s
  obtain ⟨hpc', hrun', hrb', hmem', htpidr', hdit', hos', hexcl', hicache', hfpcr',
    hsve', hzva', hcache', hcpu', hexclMon'⟩ :=
    hexec s htrun hts_pc hrb_eq hva hread.1 hread.2
  have hex_det : (Arm64.execInst inst s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov, hdet s]; rfl
  refine pure_intro_sep ⟨execThreadPure ms.ms os ts inst,
    MtStep.exec hge hos_ms htrun hts_fw hfetch hnot_svc hex_det⟩ ?_
  apply BI.forall_intro; intro ms'_raw; apply BI.wand_intro_left
  refine pure_elim_sep_l fun hstep => ?_
  have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' s'.exclMon false := by
    rw [mtStep_exec_inv hos_ms hts_fw hfetch hnot_svc hstep hmov (hdet s)
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts), hexecThread]
  subst hms'_raw
  let ms' := ms.applyThreadSingle tid ts s' s'.exclMon false
  have hms'_ms : ms'.ms = ms.ms.applyThreadSingle os ts s' s'.exclMon false :=
    ms_applyThreadSingle_of_lthreads hl
  have hrel : GhostMtStepRel ms ms' tid :=
    ghostMtStepRel_applyThreadSingle ms tid ts s' s'.exclMon false
  have htn : threadNextU ms' tid =
      .runnable (pc + 4#64) := by rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hmon_pres : ExclMonPreservedOrCleared ms ms' :=
    exclMonPreserved_applyThreadSingle hts (Or.inr hexclMon')
  have hnot_gt : ¬ ms'.nextTid > ms.nextTid := by
    simp [ms', GhostMtState.applyThreadSingle]
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem, ownTraceChanAuth (Extra := Extra) tr rem) ∗
            (ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ownExclMonAuth ms ∗
             erasedTrace ∗ codeWord pc word ∗ ptsToBytes ea dq bs ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem => ?_)
  refine bupd_step
    (mtStateAuth_update_regs_apply (newMon := s'.exclMon) (invOthers := false)
      hts hva hsig hrb' hmem' htpidr' hdit' hos' hexcl'
      (hicache := fun a => by rw [hicache']; exact Nat.le_refl _)
      (hfpcr := hfpcr')
      (hmov := fun h => by rw [hsve']; exact h) (hzva := hzva') (hcache := hcache') (hcpu := hcpu'))
    (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            (ownTraceChanAuth tr rem ∗ ownExclMonAuth ms ∗ erasedTrace ∗ codeWord pc word ∗
             ptsToBytes ea dq bs ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (exclMon_step_ro hmem' (by simp [ms', GhostMtState.applyThreadSingle]) hmon_pres)
    (entails_of_ac (show _ =
      iprop(ownExclMonAuth (Extra := Extra) ms ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ ownTraceChanAuth tr rem ∗ erasedTrace ∗
             codeWord pc word ∗ ptsToBytes ea dq bs ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
      (ms.ms.applyThreadSingle os ts s' s'.exclMon false)) rem)
    (entails_of_ac (show _ =
      iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ∗
            (ownExclMonAuth ms' ∗
             ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ codeWord pc word ∗ ptsToBytes ea dq bs ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem', ownTraceChanAuth (Extra := Extra)
              (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon false)) rem') ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ ownExclMonAuth ms' ∗
             erasedTrace ∗ codeWord pc word ∗ ptsToBytes ea dq bs ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem' => ?_)
  refine Entails.trans ?_ BIUpdate.intro
  refine Entails.trans ?_ (BI.exists_intro ms')
  simp only [hnot_gt, ↓reduceIte]
  refine pure_intro_sep ⟨hms'_ms, hrel⟩ ?_
  have hsi := mtStateInterpStop_applyThreadSingle_running (Extra := Extra)
    (prog := prog) (stop := stop) (newMon := s'.exclMon) (invOthers := false)
    (tr' := tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon false))
    (rem' := rem') hwf hge hts htrun hts_fw hrun'
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms' ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗
             ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os
               (ms.ms.applyThreadSingle os ts s' s'.exclMon false)) rem' ∗
             blockedRegsPoolU ms (ms.nextTid - 1) ∗
             ownExclMonAuth ms') ∗
            (regsOwnAt tid rb' ∗ ptsToBytes ea dq bs) ∗
            (erasedTrace ∗ codeWord pc word)) by ac_rfl)) ?_
  exact (BI.sep_mono_left hsi).trans <| (BI.sep_mono_right BI.sep_elim_left).trans <|
    BI.sep_mono_right <| (pure_intro_sep htn .rfl).trans <| BI.sep_emp.mpr.trans <|
    BI.sep_mono_right <| BI.sep_emp.mpr.trans (BI.sep_mono_left wokenRegsPoolU_applyThreadSingle)

private theorem wpOneStep_memWrite {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {inst : Instr}
    {oldBs newBs : List (BitVec 8)} {rb rb' : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hexecThread : ∀ ms tid ts, execThreadPure ms tid ts inst =
      ms.applyThreadSingle tid ts (Arm64.execInstPure inst (ms.toThreadSingle ts))
        (Arm64.execInstPure inst (ms.toThreadSingle ts)).exclMon true)
    (hlen_eq : oldBs.length = newBs.length) (hlen : oldBs.length ≤ 2 ^ 64)
    (hexec : ∀ s : Arm64.State,
      s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb → UserVaMapped s.mem →
      s.mem.canWrite ea oldBs.length = true →
      let s' := Arm64.execInstPure inst s
      s'.pc = pc + 4#64 ∧ s'.status = .Running ∧ MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.dit = s.dit ∧
      s'.os = s.os ∧ s'.exclFails.length ≤ s.exclFails.length ∧ s'.icache = s.icache ∧
      s'.fpcr = s.fpcr ∧ s'.sve = s.sve ∧ s'.zvaGranule = s.zvaGranule ∧
      s'.cacheLine = s.cacheLine ∧ s'.cpu = s.cpu)
    (hdet : ∀ s : Arm64.State, Arm64.execInstCore inst s = .det (Arm64.execInstPure inst s) := by intro _; rfl) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsToBytes ea (.own 1) oldBs) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb' ∗
              exclMonAt tid none ∗ ptsToBytes ea (.own 1) newBs)) := by
  apply wpOneStepModeStop_tot_intro_running
  intro ms os ts tr hwf hge hl htrun hts_pc hts_fw
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl htrun).2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ∗
            erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsToBytes ea (.own 1) oldBs ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure
    (by rw [codeWord_eq_atTid tid]; exact ownMtStateAuth_frag_agree ms _) fun hagree => ?_
  have hva : UserVaMapped ms.shared.mem := hagree.1
  have hsig : MtSigStateInv ms := hagree.2.1
  have hfetch : prog.fetchState (ms.toThreadSingle ts) = some inst :=
    fetchState_of_mtRel hts hts_pc halign hdec hagree.2.2
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗
            codeWord pc word ∗ erasedTrace ∗ exclMonAt tid r ∗ ptsToBytes ea (.own 1) oldBs ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_regs_eq hts) fun hrb_eq => ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ptsToBytes ea (.own 1) oldBs) ∗
            codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗ (∃ rem, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) by ac_rfl)) ?_
  refine persist_extract_pure (ownMtStateAuth_ptsToBytes_canWrite hlen hts) fun hcw => ?_
  refine persist_extract_pure (BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)) fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  let s := ms.toThreadSingle ts
  let s' := Arm64.execInstPure inst s
  obtain ⟨hpc', hrun', hrb', hmem', htpidr', hdit', hos', hexcl', hicache', hfpcr',
    hsve', hzva', hcache', hcpu'⟩ :=
    hexec s htrun hts_pc hrb_eq hva hcw
  have hex_det : (Arm64.execInst inst s).Rel s' := by
    unfold Arm64.execInst; rw [show s.sve.pendingMovprfx = none from hmov, hdet s]; rfl
  refine pure_intro_sep ⟨execThreadPure ms.ms os ts inst,
    MtStep.exec hge hos_ms htrun hts_fw hfetch hnot_svc hex_det⟩ ?_
  apply BI.forall_intro; intro ms'_raw; apply BI.wand_intro_left
  refine pure_elim_sep_l fun hstep => ?_
  have hms'_raw : ms'_raw = ms.ms.applyThreadSingle os ts s' s'.exclMon true := by
    rw [mtStep_exec_inv hos_ms hts_fw hfetch hnot_svc hstep hmov (hdet s)
      (hno_sig := fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts)
      (hdep := mtStateWfU_sigTrampolineDepth hwf hts), hexecThread]
  subst hms'_raw
  let ms' := ms.applyThreadSingle tid ts s' s'.exclMon true
  have hms'_ms : ms'.ms = ms.ms.applyThreadSingle os ts s' s'.exclMon true :=
    ms_applyThreadSingle_of_lthreads hl
  have hrel : GhostMtStepRel ms ms' tid :=
    ghostMtStepRel_applyThreadSingle ms tid ts s' s'.exclMon true
  have htn : threadNextU ms' tid =
      .runnable (pc + 4#64) := by rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  have hnot_gt : ¬ ms'.nextTid > ms.nextTid := by
    simp [ms', GhostMtState.applyThreadSingle]
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem, ownTraceChanAuth (Extra := Extra) tr rem) ∗
            (ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ptsToBytes ea (.own 1) oldBs ∗
             ownExclMonAuth ms ∗ exclMonAt tid r ∗
             erasedTrace ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem => ?_)
  refine bupd_step
    (mtStateAuth_update_regs_writeBytes_apply (newMon := s'.exclMon) (invOthers := true)
      hts hva hsig hlen_eq hlen hrb' hmem' htpidr' hdit' hos' hexcl'
      (hicache := fun a => by rw [hicache']; exact Nat.le_refl _)
      (hfpcr := hfpcr')
      (hmov := fun h => by rw [hsve']; exact h) (hzva := hzva') (hcache := hcache') (hcpu := hcpu'))
    (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗ ptsToBytes ea (.own 1) oldBs) ∗
            (ownTraceChanAuth tr rem ∗ ownExclMonAuth ms ∗ exclMonAt tid r ∗
             erasedTrace ∗ codeWord pc word ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (exclMon_step_write (ms := ms) (tid := tid) (ts := ts) (s' := s') (newMon := s'.exclMon) (r := r))
    (entails_of_ac (show _ =
      iprop((ownExclMonAuth (Extra := Extra) ms ∗ exclMonAt tid r) ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ ptsToBytes ea (.own 1) newBs ∗
             ownTraceChanAuth tr rem ∗ erasedTrace ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine bupd_step
    (traceChan_erased_bupd tr (mtStepEffects prog ms.ms os
      (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem)
    (entails_of_ac (show _ =
      iprop((ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ∗
            (ownExclMonAuth ms' ∗
             exclMonAt tid none ∗
             ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ ptsToBytes ea (.own 1) newBs ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans (entails_of_ac (show _ =
      iprop((∃ rem', ownTraceChanAuth (Extra := Extra)
              (tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem') ∗
            (ownMtStateAuth ms' ∗
             regsOwnAt tid rb' ∗ ptsToBytes ea (.own 1) newBs ∗
             ownExclMonAuth ms' ∗
             exclMonAt tid none ∗ erasedTrace ∗ codeWord pc word ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗ blockedRegsPoolU ms (ms.nextTid - 1))) by ac_rfl)) ?_
  refine Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun rem' => ?_)
  refine Entails.trans ?_ BIUpdate.intro
  refine Entails.trans ?_ (BI.exists_intro ms')
  simp only [hnot_gt, ↓reduceIte]
  refine pure_intro_sep ⟨hms'_ms, hrel⟩ ?_
  have hsi := mtStateInterpStop_applyThreadSingle_running (Extra := Extra)
    (prog := prog) (stop := stop) (newMon := s'.exclMon) (invOthers := true)
    (tr' := tr ++ mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' s'.exclMon true))
    (rem' := rem') hwf hge hts htrun hts_fw hrun'
  refine Entails.trans (entails_of_ac (show _ =
      iprop((ownMtStateAuth (Extra := Extra) ms' ∗
             ownSpawnAuth (mtIsMultiThreaded ms) ∗
             ownTraceChanAuth (tr ++ mtStepEffects prog ms.ms os
               (ms.ms.applyThreadSingle os ts s' s'.exclMon true)) rem' ∗
             blockedRegsPoolU ms (ms.nextTid - 1) ∗
             ownExclMonAuth ms') ∗
            (regsOwnAt tid rb' ∗ exclMonAt tid none ∗ ptsToBytes ea (.own 1) newBs) ∗
            (erasedTrace ∗ codeWord pc word)) by ac_rfl)) ?_
  exact (BI.sep_mono_left hsi).trans <| (BI.sep_mono_right BI.sep_elim_left).trans <|
    BI.sep_mono_right <| (pure_intro_sep htn .rfl).trans <| BI.sep_emp.mpr.trans <|
    BI.sep_mono_right <| BI.sep_emp.mpr.trans (BI.sep_mono_left wokenRegsPoolU_applyThreadSingle)

private theorem writeBytes_append_mem (m : Memory) (ea : BitVec 64) (bs1 bs2 : List (BitVec 8)) :
    m.writeBytes ea (bs1 ++ bs2) =
      (m.writeBytes ea bs1).writeBytes (ea + BitVec.ofNat 64 bs1.length) bs2 := by
  induction bs1 generalizing m ea with
  | nil => simp [AsmCore.Mem.writeBytes]
  | cons b rest ih =>
    simp only [List.cons_append, AsmCore.Mem.writeBytes, List.length_cons]
    rw [ih (m.write8 ea b) (ea + 1#64)]; congr 1; bv_omega

private theorem allPerm_split (m : Memory) (p : Option Perm → Bool) (a : BitVec 64) (k n : Nat) :
    m.allPerm p a (k + n) = (m.allPerm p a k && m.allPerm p (a + BitVec.ofNat 64 k) n) := by
  induction k generalizing a with
  | zero => simp [AsmCore.Mem.allPerm]
  | succ j ih =>
    rw [Nat.succ_add, AsmCore.Mem.allPerm, AsmCore.Mem.allPerm, ih (a + 1#64), Bool.and_assoc]
    have hadd : a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hadd]

private theorem allMetaReadable_split (m : Memory) (a : BitVec 64) (k n : Nat) :
    m.allMetaReadable a (k + n) = (m.allMetaReadable a k && m.allMetaReadable (a + BitVec.ofNat 64 k) n) := by
  induction k generalizing a with
  | zero => simp [AsmCore.Mem.allMetaReadable]
  | succ j ih =>
    rw [Nat.succ_add, AsmCore.Mem.allMetaReadable, AsmCore.Mem.allMetaReadable, ih (a + 1#64), Bool.and_assoc]
    have hadd : a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hadd]

private theorem canRead_16_split {m : Memory} {a : BitVec 64} (h : m.canRead a 16 = true) :
    m.canRead a 8 = true ∧ m.canRead (a + 8#64) 8 = true := by
  simp only [AsmCore.Mem.canRead, Bool.and_eq_true] at h ⊢
  have h1 := allPerm_split m (·.r) a 8 8
  have h2 := allMetaReadable_split m a 8 8
  rw [show 8 + 8 = 16 from rfl] at h1 h2
  rw [h1, Bool.and_eq_true] at h
  rw [h2, Bool.and_eq_true] at h
  exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩

private theorem canWrite_16_split {m : Memory} {a : BitVec 64} (h : m.canWrite a 16 = true) :
    m.canWrite a 8 = true ∧ m.canWrite (a + 8#64) 8 = true := by
  simp only [AsmCore.Mem.canWrite] at h ⊢
  have h1 := allPerm_split m (fun p => p.w && !p.x) a 8 8
  rw [show 8 + 8 = 16 from rfl] at h1
  rw [h1, Bool.and_eq_true] at h
  exact h

private theorem write32_eq_writeBytes (m : Memory) (ea : BitVec 64) (v : BitVec 32) :
    m.write32 ea v = m.writeBytes ea (leBytes32 v) := by
  simp only [AsmCore.Mem.write32, leBytes32, AsmCore.Mem.writeBytes, BitVec.add_zero]
  rw [show ea + 1#64 + 1#64 = ea + 2#64 by bv_omega,
      show ea + 2#64 + 1#64 = ea + 3#64 by bv_omega]

private theorem write64_eq_writeBytes (m : Memory) (ea : BitVec 64) (v : BitVec 64) :
    m.write64 ea v = m.writeBytes ea (leBytes64 v) := by
  simp only [AsmCore.Mem.write64, leBytes64, AsmCore.Mem.writeBytes, BitVec.add_zero]
  rw [show ea + 1#64 + 1#64 = ea + 2#64 by bv_omega,
      show ea + 2#64 + 1#64 = ea + 3#64 by bv_omega,
      show ea + 3#64 + 1#64 = ea + 4#64 by bv_omega,
      show ea + 4#64 + 1#64 = ea + 5#64 by bv_omega,
      show ea + 5#64 + 1#64 = ea + 6#64 by bv_omega,
      show ea + 6#64 + 1#64 = ea + 7#64 by bv_omega]

public theorem wpOneStep_ldr64_offset {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v : BitVec 64}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid (rb.writeReg64 rt v) ∗ ptsTo64 ea dq v)) := by
  rw [← ptsToBytes_leBytes64_eq]
  refine wpOneStep_memRead halign hdec (by simp) (fun _ _ _ => rfl) ?_
  intro s hrun hpc hrb hva hcr hr8
  have hbase : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hr64 : s.mem.read64 ea = v := read64_of_read8_leBytes64 hr8
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (n := 8) (by decide) (by decide) (by simpa [leBytes64_len] using hcr)
  have hs' : Arm64.execInstPure (.ldr .W64 .W64 false rt (.Offset rn off)) s =
      (s.writeReg .W64 rt v).advancePC := by
    simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_sp hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, hea, huntag, MemWidth.bytes, leBytes64_len] at hcr ⊢
    simp [hcr, AsmCore.Mem.readSized, hr64]
  rw [hs']
  refine ⟨?_, ?_, by rw [← hrb]; exact MachineRegs.ofState_writeReg64 s rt v,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, CpuState.zvaGranule, CpuState.cacheLine, hpc, hrun]

public theorem wpOneStep_str64_offset {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old : BitVec 64}
    {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W64 rt (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗
              exclMonAt tid none ∗ ptsTo64 ea (.own 1) (rb.readReg64 rt))) := by
  rw [← ptsToBytes_leBytes64_eq, ← ptsToBytes_leBytes64_eq]
  refine wpOneStep_memWrite halign hdec (by simp) (fun _ _ _ => rfl) (by simp)
    (by simp) ?_
  intro s hrun hpc hrb hva hcw
  have hbase : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (n := 8) (by decide) (by decide) (by simpa [leBytes64_len] using hcw)
  have hs' : Arm64.execInstPure (.str .W64 rt (.Offset rn off)) s =
      (s.storeMem (s.mem.write64 ea (rb.readReg64 rt))).advancePC := by
    simp only [Arm64.execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_sp hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, hea, huntag, MemWidth.bytes, leBytes64_len] at hcw ⊢
    simp [hcw, AsmCore.Mem.writeSized, hrt]
  rw [hs']
  refine ⟨?_, ?_, by rw [← hrb]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [CpuState.advancePC, CpuState.storeMem, CpuState.zvaGranule, CpuState.cacheLine, write64_eq_writeBytes, hpc, hrun]

public theorem wpOneStep_strb_regOff {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {old : BitVec 8}
    {rn rm rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W8 rt (.RegOffset rn rm .UXTX 0)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + rb.readReg64 rm = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsToBytes ea (.own 1) [old]) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗
              exclMonAt tid none ∗ ptsToBytes ea (.own 1) [(rb.readReg64 rt).truncate 8])) := by
  refine wpOneStep_memWrite halign hdec (by simp) (fun _ _ _ => rfl) rfl (by simp) ?_
  intro s hrun hpc hrb hva hcw
  have hbase : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hidx : s.readReg64 rm = rb.readReg64 rm := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (n := 1) (by decide) (by decide) (by simpa using hcw)
  have hs' : Arm64.execInstPure (.str .W8 rt (.RegOffset rn rm .UXTX 0)) s =
      (s.storeMem (s.mem.write8 ea ((rb.readReg64 rt).truncate 8))).advancePC := by
    simp only [Arm64.execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_ne_sp hrn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, hidx, extendVal, BitVec.shiftLeft_zero, hea, huntag, MemWidth.bytes,
      List.length_singleton] at hcw ⊢
    simp [hcw, AsmCore.Mem.writeSized, hrt]
  rw [hs']
  refine ⟨?_, ?_, by rw [← hrb]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [CpuState.advancePC, CpuState.storeMem, CpuState.zvaGranule, CpuState.cacheLine, AsmCore.Mem.writeBytes, hpc, hrun]

public theorem wpOneStep_str32_regOff {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {old : BitVec 32}
    {rn rm rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W32 rt (.RegOffset rn rm .UXTX 2)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + (rb.readReg64 rm <<< 2) = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo32 ea (.own 1) old) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗
              exclMonAt tid none ∗ ptsTo32 ea (.own 1) ((rb.readReg64 rt).truncate 32))) := by
  rw [← ptsToBytes_leBytes32_eq, ← ptsToBytes_leBytes32_eq]
  refine wpOneStep_memWrite halign hdec (by simp) (fun _ _ _ => rfl) (by simp)
    (by simp) ?_
  intro s hrun hpc hrb hva hcw
  have hbase : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hidx : s.readReg64 rm = rb.readReg64 rm := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (n := 4) (by decide) (by decide) (by simpa [leBytes32_length] using hcw)
  have hs' : Arm64.execInstPure (.str .W32 rt (.RegOffset rn rm .UXTX 2)) s =
      (s.storeMem (s.mem.write32 ea ((rb.readReg64 rt).truncate 32))).advancePC := by
    simp only [Arm64.execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_ne_sp hrn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, hidx, extendVal, hea, huntag, MemWidth.bytes, leBytes32_length] at hcw ⊢
    simp [hcw, AsmCore.Mem.writeSized, hrt]
  rw [hs']
  refine ⟨?_, ?_, by rw [← hrb]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [CpuState.advancePC, CpuState.storeMem, CpuState.zvaGranule, CpuState.cacheLine, write32_eq_writeBytes, hpc, hrun]

public theorem wpOneStep_ldr32_postIdx {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word v : BitVec 32}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W32 false rt (.PostIndex rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg .W32 rt (v.zeroExtend 64)) ∗
              ptsTo32 ea dq v)) := by
  rw [← ptsToBytes_leBytes32_eq]
  refine wpOneStep_memRead halign hdec (by simp) (fun _ _ _ => rfl) ?_
  intro s hrun hpc hrb hva hcr hr8
  have hbase : s.readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hr32 : s.mem.read32 ea = v := read32_of_read8_leBytes32 hr8
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (n := 4) (by decide) (by decide) (by simpa [leBytes32_length] using hcr)
  have hs' : Arm64.execInstPure (.ldr .W32 .W32 false rt (.PostIndex rn off)) s =
      ((s.writeReg64 rn (ea + off)).writeReg .W32 rt (v.zeroExtend 64)).advancePC := by
    simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_ne_sp hrn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, huntag, MemWidth.bytes, leBytes32_length] at hcr ⊢
    simp [hcr, AsmCore.Mem.readSized, hr32]
  rw [hs']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpc]
  · simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hrun]
  · rw [← hrb]
    exact (MachineRegs.ofState_writeReg _ .W32 rt (v.zeroExtend 64)).trans
      (congrArg (fun r => r.writeReg .W32 rt (v.zeroExtend 64))
        (MachineRegs.ofState_writeReg64 s rn (ea + off)))
  all_goals simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, CpuState.zvaGranule, CpuState.cacheLine]

public theorem wpOneStep_stp64_offset {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old1 old2 : BitVec 64}
    {rn rt1 rt2 : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stp .W64 rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
              ptsTo64 ea (.own 1) (rb.readReg64 rt1) ∗
              ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2))) := by
  have hpair : ∀ (v1 v2 : BitVec 64),
      iprop(ptsTo64 (Extra := Extra) ea (.own 1) v1 ∗ ptsTo64 (ea + 8#64) (.own 1) v2) =
        ptsToBytes ea (.own 1) (leBytes64 v1 ++ leBytes64 v2) := fun v1 v2 => by
    rw [ptsToBytes_append ea (.own 1) (leBytes64 v1) (leBytes64 v2) (by simp),
        leBytes64_len, ptsToBytes_leBytes64_eq, ptsToBytes_leBytes64_eq]
  have h1 := wpOneStep_memWrite (Extra := Extra) (prog := prog) (stop := stop) (W := W)
    (tid := tid) (E := E) (pc := pc) (ea := ea) (word := word)
    (inst := .stp .W64 rt1 rt2 (.Offset rn off))
    (oldBs := leBytes64 old1 ++ leBytes64 old2)
    (newBs := leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2))
    (rb := rb) (rb' := rb) (r := r) halign hdec (by simp) (fun _ _ _ => rfl)
    (by simp) (by simp) (by
      intro s hrun hpc hrb hva hcw
      have hcw16 : s.mem.canWrite ea 16 = true := by simpa using hcw
      obtain ⟨hcw1, hcw2⟩ := canWrite_16_split hcw16
      have huntag1 : s.untagDataAddr ea = ea :=
        AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw1
      have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
        AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw2
      have hbase : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
      have hrt1 : s.readReg64 rt1 = rb.readReg64 rt1 := by rw [← MachineRegs.readReg64_ofState, hrb]
      have hrt2 : s.readReg64 rt2 = rb.readReg64 rt2 := by rw [← MachineRegs.readReg64_ofState, hrb]
      have hs' : Arm64.execInstPure (.stp .W64 rt1 rt2 (.Offset rn off)) s =
          (s.storeMem ((s.mem.write64 ea (rb.readReg64 rt1)).write64 (ea + 8#64) (rb.readReg64 rt2))).advancePC := by
        simp only [Arm64.execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg,
          checkRegSPAligned_of_sp hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          evalAddrMode, hbase, hea, huntag1, huntag2, MemWidth.bytes, hcw1, hcw2, Bool.and_self]
        simp [AsmCore.Mem.writeSized, hrt1, hrt2]
      rw [hs']
      have hwm : (s.mem.write64 ea (rb.readReg64 rt1)).write64 (ea + 8#64) (rb.readReg64 rt2) =
          s.mem.writeBytes ea (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)) := by
        rw [writeBytes_append_mem, leBytes64_len, ← write64_eq_writeBytes, ← write64_eq_writeBytes]
      refine ⟨?_, ?_, by rw [← hrb]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [CpuState.advancePC, CpuState.storeMem, CpuState.zvaGranule, CpuState.cacheLine, hwm, hpc, hrun])
  rw [hpair (rb.readReg64 rt1) (rb.readReg64 rt2)]
  refine (entails_of_ac (show _ = iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ exclMonAt tid r ∗
      (ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2)) by ac_rfl)).trans ?_
  rw [hpair old1 old2]
  exact h1

public theorem wpOneStep_ldp64_offset {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v1 v2 : BitVec 64}
    {rn rt1 rt2 : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
              ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2)) := by
  have hpair : iprop(ptsTo64 (Extra := Extra) ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2) =
      ptsToBytes ea dq (leBytes64 v1 ++ leBytes64 v2) := by
    rw [ptsToBytes_append ea dq (leBytes64 v1) (leBytes64 v2) (by simp),
        leBytes64_len, ptsToBytes_leBytes64_eq, ptsToBytes_leBytes64_eq]
  have h1 := wpOneStep_memRead (Extra := Extra) (prog := prog) (stop := stop) (W := W)
    (tid := tid) (E := E) (pc := pc) (ea := ea) (word := word)
    (inst := .ldp .W64 false rt1 rt2 (.Offset rn off))
    (dq := dq) (bs := leBytes64 v1 ++ leBytes64 v2)
    (rb := rb) (rb' := (rb.writeReg64 rt1 v1).writeReg64 rt2 v2)
    halign hdec (by simp) (fun _ _ _ => rfl) (by
      intro s hrun hpc hrb hva hcr hr8
      have hcr16 : s.mem.canRead ea 16 = true := by simpa using hcr
      obtain ⟨hcr1, hcr2⟩ := canRead_16_split hcr16
      have huntag1 : s.untagDataAddr ea = ea :=
        AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr1
      have huntag2 : s.untagDataAddr (ea + 8#64) = ea + 8#64 :=
        AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hcr2
      have hbase : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
      have hr64_1 : s.mem.read64 ea = v1 := read64_of_read8_leBytes64 fun i hi => by
        have h := hr8 i (by simp; omega)
        rw [List.getElem_append_left (by simp; omega)] at h
        exact h
      have hr64_2 : s.mem.read64 (ea + 8#64) = v2 := read64_of_read8_leBytes64 fun i hi => by
        have h := hr8 (8 + i) (by simp; omega)
        rw [List.getElem_append_right (by simp)] at h
        have haddr : ea + BitVec.ofNat 64 (8 + i) = ea + 8#64 + BitVec.ofNat 64 i := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [haddr] at h
        rw [h]; congr 1
        simp
      have hs' : Arm64.execInstPure (.ldp .W64 false rt1 rt2 (.Offset rn off)) s =
          ((s.writeReg .W64 rt1 v1).writeReg .W64 rt2 v2).advancePC := by
        simp only [Arm64.execInstPure, execLdp, checkAddrSPAligned, AddrMode.baseReg,
          checkRegSPAligned_of_sp hrb hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          evalAddrMode, hbase, hea, huntag1, huntag2, MemWidth.bytes, hcr1, hcr2, Bool.and_self]
        simp [AsmCore.Mem.readSized, hr64_1, hr64_2]
      rw [hs']
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hpc]
      · simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hrun]
      · rw [← hrb]
        exact (MachineRegs.ofState_writeReg64 _ rt2 v2).trans
          (congrArg (fun r => r.writeReg64 rt2 v2) (MachineRegs.ofState_writeReg64 s rt1 v1))
      all_goals simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, CpuState.zvaGranule, CpuState.cacheLine])
  rw [hpair]
  exact h1

public theorem wpOneStep_ldrb_regOff {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {b : BitVec 8}
    {rn rm rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W8 false rt (.RegOffset rn rm .UXTX 0)))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn + rb.readReg64 rm = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsToBytes ea dq [b]) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc (fun tn =>
        iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
              regsOwnAt tid (rb.writeReg .W32 rt (b.zeroExtend 64)) ∗
              ptsToBytes ea dq [b])) := by
  refine wpOneStep_memRead halign hdec (by simp) (fun _ _ _ => rfl) ?_
  intro s hrun hpc hrb hva hcr hr8
  have hbase : s.readReg64 rn = rb.readReg64 rn := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hidx : s.readReg64 rm = rb.readReg64 rm := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hr0 : s.mem.read8 ea = b := by
    have h := hr8 0 (by simp)
    simpa [BitVec.add_zero] using h
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (n := 1) (by decide) (by decide) (by simpa using hcr)
  have hs' : Arm64.execInstPure (.ldr .W32 .W8 false rt (.RegOffset rn rm .UXTX 0)) s =
      (s.writeReg .W32 rt (b.zeroExtend 64)).advancePC := by
    simp only [Arm64.execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned_of_ne_sp hrn, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      evalAddrMode, hbase, hidx, extendVal, BitVec.shiftLeft_zero, hea, huntag, MemWidth.bytes,
      List.length_singleton] at hcr ⊢
    simp [hcr, AsmCore.Mem.readSized, hr0]
  rw [hs']
  refine ⟨?_, ?_, by rw [← hrb]; exact MachineRegs.ofState_writeReg s .W32 rt (b.zeroExtend 64),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, CpuState.zvaGranule, CpuState.cacheLine, hpc, hrun]

public theorem wpStop_ldr64_offset {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v : BitVec 64}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .W64 false rt (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo64 ea dq v ∗
          (regsOwnAt tid (rb.writeReg64 rt v) -∗ ptsTo64 ea dq v -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  mt_start as ⟨#hCw, ⟨#hEr, ⟨hR, ⟨hPt, hK⟩⟩⟩⟩
  have h1 := wpOneStep_ldr64_offset (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpStop prog stop) (tid := tid) (E := E) (pc := pc) (ea := ea) (off := off)
    (word := word) (v := v) (rn := rn) (rt := rt) (dq := dq) (rb := rb) halign hdec hsp hea
  mt_apply (wpStop_step_one h1)
  mt_splitl [hR, hPt]; · mt_frame
  mt_modintro; mt_intro _ ⟨hR', hPt'⟩
  mt_specialize hK with hR' hPt'; mt_exact hK

public theorem wpStop_str64_offset {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old : BitVec 64}
    {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W64 rt (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗ ptsTo64 ea (.own 1) (rb.readReg64 rt) -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  mt_start as ⟨#hCw, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hPt, hK⟩⟩⟩⟩⟩
  have h1 := wpOneStep_str64_offset (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpStop prog stop) (tid := tid) (E := E) (pc := pc) (ea := ea) (off := off)
    (word := word) (old := old) (rn := rn) (rt := rt) (rb := rb) (r := r) halign hdec hsp hea
  mt_apply (wpStop_step_one h1)
  mt_splitl [hR, hEx, hPt]; · mt_frame
  mt_modintro; mt_intro _ ⟨hR', ⟨hEx', hPt'⟩⟩
  mt_specialize hK with hR' hEx' hPt'; mt_exact hK

public theorem wpStop_stp64_offset {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {old1 old2 : BitVec 64}
    {rn rt1 rt2 : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stp .W64 rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo64 ea (.own 1) old1 ∗ ptsTo64 (ea + 8#64) (.own 1) old2 ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗
            ptsTo64 ea (.own 1) (rb.readReg64 rt1) -∗
            ptsTo64 (ea + 8#64) (.own 1) (rb.readReg64 rt2) -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  mt_start as ⟨#hCw, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hP1, ⟨hP2, hK⟩⟩⟩⟩⟩⟩
  have h1 := wpOneStep_stp64_offset (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpStop prog stop) (tid := tid) (E := E) (pc := pc) (ea := ea) (off := off)
    (word := word) (old1 := old1) (old2 := old2) (rn := rn) (rt1 := rt1) (rt2 := rt2)
    (rb := rb) (r := r) halign hdec hsp hea
  mt_apply (wpStop_step_one h1)
  mt_splitl [hR, hEx, hP1, hP2]; · mt_frame
  mt_modintro; mt_intro _ ⟨hR', ⟨hEx', ⟨hP1', hP2'⟩⟩⟩
  mt_specialize hK with hR' hEx' hP1' hP2'; mt_exact hK

public theorem wpStop_ldp64_offset {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word : BitVec 32} {v1 v2 : BitVec 64}
    {rn rt1 rt2 : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldp .W64 false rt1 rt2 (.Offset rn off)))
    (hsp : rn = .sp → rb.sp.toNat % 16 = 0)
    (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo64 ea dq v1 ∗ ptsTo64 (ea + 8#64) dq v2 ∗
          (regsOwnAt tid ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) -∗
            ptsTo64 ea dq v1 -∗ ptsTo64 (ea + 8#64) dq v2 -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  mt_start as ⟨#hCw, ⟨#hEr, ⟨hR, ⟨hP1, ⟨hP2, hK⟩⟩⟩⟩⟩
  have h1 := wpOneStep_ldp64_offset (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpStop prog stop) (tid := tid) (E := E) (pc := pc) (ea := ea) (off := off)
    (word := word) (v1 := v1) (v2 := v2) (rn := rn) (rt1 := rt1) (rt2 := rt2)
    (dq := dq) (rb := rb) halign hdec hsp hea
  mt_apply (wpStop_step_one h1)
  mt_splitl [hR, hP1, hP2]; · mt_frame
  mt_modintro; mt_intro _ ⟨hR', ⟨hP1', hP2'⟩⟩
  mt_specialize hK with hR' hP1' hP2'; mt_exact hK

public theorem wpStop_ldrb_regOff {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {b : BitVec 8}
    {rn rm rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W8 false rt (.RegOffset rn rm .UXTX 0)))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn + rb.readReg64 rm = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsToBytes ea dq [b] ∗
          (regsOwnAt tid (rb.writeReg .W32 rt (b.zeroExtend 64)) -∗
            ptsToBytes ea dq [b] -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  mt_start as ⟨#hCw, ⟨#hEr, ⟨hR, ⟨hB, hK⟩⟩⟩⟩
  have h1 := wpOneStep_ldrb_regOff (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpStop prog stop) (tid := tid) (E := E) (pc := pc) (ea := ea)
    (word := word) (b := b) (rn := rn) (rm := rm) (rt := rt) (dq := dq) (rb := rb)
    halign hdec hrn hea
  mt_apply (wpStop_step_one h1)
  mt_splitl [hR, hB]; · mt_frame
  mt_modintro; mt_intro _ ⟨hR', hB'⟩
  mt_specialize hK with hR' hB'; mt_exact hK

public theorem wpStop_strb_regOff {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {old : BitVec 8}
    {rn rm rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W8 rt (.RegOffset rn rm .UXTX 0)))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn + rb.readReg64 rm = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsToBytes ea (.own 1) [old] ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗
            ptsToBytes ea (.own 1) [(rb.readReg64 rt).truncate 8] -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  mt_start as ⟨#hCw, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hB, hK⟩⟩⟩⟩⟩
  have h1 := wpOneStep_strb_regOff (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpStop prog stop) (tid := tid) (E := E) (pc := pc) (ea := ea)
    (word := word) (old := old) (rn := rn) (rm := rm) (rt := rt) (rb := rb) (r := r)
    halign hdec hrn hea
  mt_apply (wpStop_step_one h1)
  mt_splitl [hR, hEx, hB]; · mt_frame
  mt_modintro; mt_intro _ ⟨hR', ⟨hEx', hB'⟩⟩
  mt_specialize hK with hR' hEx' hB'; mt_exact hK

public theorem wpStop_str32_regOff {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {pc ea : BitVec 64} {word : BitVec 32} {old : BitVec 32}
    {rn rm rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W32 rt (.RegOffset rn rm .UXTX 2)))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn + (rb.readReg64 rm <<< 2) = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo32 ea (.own 1) old ∗
          (regsOwnAt tid rb -∗ exclMonAt tid none -∗
            ptsTo32 ea (.own 1) ((rb.readReg64 rt).truncate 32) -∗
            wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  mt_start as ⟨#hCw, ⟨#hEr, ⟨hR, ⟨hEx, ⟨hPt, hK⟩⟩⟩⟩⟩
  have h1 := wpOneStep_str32_regOff (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpStop prog stop) (tid := tid) (E := E) (pc := pc) (ea := ea)
    (word := word) (old := old) (rn := rn) (rm := rm) (rt := rt) (rb := rb) (r := r)
    halign hdec hrn hea
  mt_apply (wpStop_step_one h1)
  mt_splitl [hR, hEx, hPt]; · mt_frame
  mt_modintro; mt_intro _ ⟨hR', ⟨hEx', hPt'⟩⟩
  mt_specialize hK with hR' hEx' hPt'; mt_exact hK

public theorem wpStop_ldr32_postIdx {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset}
    {pc ea off : BitVec 64} {word v : BitVec 32}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W32 false rt (.PostIndex rn off)))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ptsTo32 ea dq v ∗
          (regsOwnAt tid ((rb.writeReg64 rn (ea + off)).writeReg .W32 rt (v.zeroExtend 64)) -∗
            ptsTo32 ea dq v -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  mt_start as ⟨#hCw, ⟨#hEr, ⟨hR, ⟨hPt, hK⟩⟩⟩⟩
  have h1 := wpOneStep_ldr32_postIdx (Extra := Extra) (prog := prog) (stop := stop)
    (W := wpStop prog stop) (tid := tid) (E := E) (pc := pc) (ea := ea) (off := off)
    (word := word) (v := v) (rn := rn) (rt := rt) (dq := dq) (rb := rb)
    halign hdec hrn hea
  mt_apply (wpStop_step_one h1)
  mt_splitl [hR, hPt]; · mt_frame
  mt_modintro; mt_intro _ ⟨hR', hPt'⟩
  mt_specialize hK with hR' hPt'; mt_exact hK

end CaseStudies.MiniThreadRT.Proofs.Programs.FanoutCrc32
