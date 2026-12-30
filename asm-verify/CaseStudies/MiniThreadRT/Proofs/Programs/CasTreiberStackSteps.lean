/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
public import ProofLib.Arm64.Concurrent.Lib.Ipm
public import ProofLib.Arm64.Object.ElfSlice
public import ProofLib.Arm64.BV.Decode
import ProofLib.Core.Pure.Bytes
public import CaseStudies.MiniThreadRT.Proofs.Pure.Models

/-!
# Persistence, `CodeAtom` Stepping, and Pure Helpers for `cas_treiber_stack`

Provides:
- Frame-preserving `.own 1 ~~> .discard` persistence for `ptsToBytes`, `ptsTo32`, and `ptsTo64`.
- Generic `CodeAtom` instruction stepping (`pure`, `pure_lc`, `pure_later`, `adrp+add`, `bl`, `b`).
- Pure list, permutation, `sumU64`/`xorU64`, and Treiber-pack arithmetic helpers.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStack

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep AtomSep.MtIris AtomSep.ObjLink
open ProofLib.Arm64.Concurrent.Lib
open Iris Iris.BI
open CaseStudies.MiniThreadRT.Proofs.Pure

/-! ## 1. General BI & `ptsTo` Persistence Helpers -/

public theorem entails_of_ac {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P = Q) : P ⊢ Q := h ▸ .rfl

public theorem persist_extract_pure {Extra : Nat → Iris.GFunctor}
    {P Q R : MtIPropFor Extra} {φ : Prop}
    (h : P ⊢ ⌜φ⌝) (hcont : φ → iprop(P ∗ R) ⊢ Q) : iprop(P ∗ R) ⊢ Q :=
  (BI.and_intro (BI.sep_elim_left.trans h) .rfl).trans (BI.pure_elim_left hcont)

public theorem entails_cut {Extra : Nat → Iris.GFunctor} {A B Q : MtIPropFor Extra}
    (h : A ⊢ B) : iprop(A ∗ (B -∗ Q)) ⊢ Q := by
  mt_start as ⟨hA, hK⟩
  mt_apply hK
  mt_apply h
  mt_exact hA

public theorem pure_observe {Extra : Nat → Iris.GFunctor} {A Q : MtIPropFor Extra} {φ : Prop}
    (h : A ⊢ ⌜φ⌝) : iprop(A ∗ (∀ (_ : φ), A -∗ Q)) ⊢ Q := by
  refine persist_extract_pure h fun hφ => ?_
  mt_start as ⟨hA, hK⟩
  mt_specialize hK with %hφ
  mt_apply hK
  mt_exact hA

public theorem coreId_atTid_fragCodeAt (addr : BitVec 64) (bs : List (BitVec 8)) :
    Iris.ORA.CoreId (atTid mainTid (AtomSep.fragCodeAt addr bs)) := by
  refine ⟨congrArg some ?_⟩
  apply MtMachineFrag.ext
  · funext t
    show ThreadCpuFrag.coreVal ((atTid mainTid (fragCodeAt addr bs)).threads t) =
      (atTid mainTid (fragCodeAt addr bs)).threads t
    simp only [atTid, toThreadCpu, fragCodeAt]
    by_cases ht : t == mainTid
    · simp only [ht, ↓reduceIte]; rfl
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]; rfl
  · apply LinuxMemFrag.ext <;> first | rfl | (
      funext x
      change PCore.core ((fragCodeAt addr bs).codeMem x) = (fragCodeAt addr bs).codeMem x
      simp only [fragCodeAt]
      split
      · split <;> rfl
      · split <;> rfl)
  · rfl
  · rfl
  · rfl
  · rfl

public instance instPersistentFragCodeAt {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    Persistent (ownMtFrag (Extra := Extra) (atTid mainTid (AtomSep.fragCodeAt addr bs))) := by
  haveI : Iris.ORA.CoreId (atTid mainTid (AtomSep.fragCodeAt addr bs)) :=
    coreId_atTid_fragCodeAt addr bs
  exact ProofLib.Arm64.Concurrent.Lib.Ipm.instPersistentOwnMtFragCoreId _

private theorem atTid_fragPtsTo_threads (tid : Tid) (addr : BitVec 64)
    (dq : Iris.DFrac) (bs : List (BitVec 8)) :
    (atTid tid (fragPtsTo addr dq bs)).threads = fun _ => {} := by
  funext t; simp only [atTid, toThreadCpu, fragPtsTo]; split <;> rfl

private theorem mtMachine_discard_ptsToBytes (addr : BitVec 64) (dq : Iris.DFrac)
    (bs : List (BitVec 8)) :
    (◯V (atTid mainTid (fragPtsTo addr dq bs)) : MtMachineUR) ~~>
      (◯V (atTid mainTid (fragPtsTo addr .discard bs)) : MtMachineUR) := by
  let f1 : MtMachineFrag := atTid mainTid (fragPtsTo addr dq bs)
  let f2 : MtMachineFrag := atTid mainTid (fragPtsTo addr .discard bs)
  refine Iris.View.frag_update (R := MtMachineViewRel) fun a _ bf hvr => ?_
  rcases a with ⟨⟨mode, allowOom, ms⟩⟩
  rcases hvr with ⟨hva, hsig, ⟨hthreads, hshared, hlinux, hrx⟩, hconc, htot, hfpcr⟩
  have hth_eq : (f2 • bf).threads = (f1 • bf).threads := by
    funext t; change f2.threads t • bf.threads t = f1.threads t • bf.threads t
    rw [atTid_fragPtsTo_threads, atTid_fragPtsTo_threads]
  dsimp only [f1, f2] at hth_eq
  have hth_t : ∀ t, (atTid mainTid (fragPtsTo addr .discard bs) • bf).threads t =
      (atTid mainTid (fragPtsTo addr dq bs) • bf).threads t := fun t => congrFun hth_eq t
  refine ⟨hva, hsig, ⟨fun t ht => by rw [hth_eq] at ht ⊢; exact hthreads t ht, hshared, ?_, hrx⟩,
    ?_, ?_, ⟨hfpcr.1, hfpcr.2.1, ?_⟩⟩
  · rcases hlinux with ⟨hdata, hrest⟩
    refine ⟨fun x c hc => ?_, hrest⟩
    change f2.linux.dataMem x • bf.linux.dataMem x = some c at hc
    by_cases hlen : bs.length ≤ 2 ^ 64
    · by_cases hidx : (x - addr).toNat < bs.length
      · let b : DiscreteVal (BitVec 8) := ⟨bs[(x - addr).toNat]'hidx⟩
        have hf2 : f2.linux.dataMem x = some (.inr (.discard, Iris.toAgree b)) := by
          change (fragPtsTo addr .discard bs).dataMem x = _
          simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte, b]
        have hf1 : f1.linux.dataMem x = some (.inr (dq, Iris.toAgree b)) := by
          change (fragPtsTo addr dq bs).dataMem x = _
          simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte, b]
        rw [hf2] at hc
        cases hbfx : bf.linux.dataMem x with
        | none =>
          rw [hbfx] at hc; injection hc with hc_eq; subst hc_eq
          have hold : (f1 • bf).linux.dataMem x = some (.inr (dq, Iris.toAgree b)) := by
            change f1.linux.dataMem x • bf.linux.dataMem x = _; rw [hf1, hbfx]; rfl
          obtain ⟨_, b', hb', hnlf, hr8, hperm⟩ := hdata x _ hold
          refine ⟨Iris.DFrac.valid_discard, b', hb', hnlf, hr8, ?_⟩
          cases dq with
          | discard => exact hperm
          | own _ | ownDiscard _ => rw [hperm]; rfl
        | some c2 =>
          rw [hbfx] at hc
          have hold : (f1 • bf).linux.dataMem x =
              Iris.ORA.op (some (.inr (dq, Iris.toAgree b) : DataCellUR)) (some c2) := by
            change f1.linux.dataMem x • bf.linux.dataMem x = _; rw [hf1, hbfx]
          cases c2 with
          | inl _ => exact False.elim (hdata x .invalid hold)
          | invalid => exact False.elim (hdata x .invalid hold)
          | inr p2 =>
            rcases p2 with ⟨dq2, ag2⟩; injection hc with hc_eq; subst hc_eq
            obtain ⟨hdq_op, b', hb', hnlf, hr8, hperm⟩ := hdata x _ hold
            refine ⟨Iris.ORA.Discrete.discrete_valid (Iris.DFrac.update_discard 0 (some dq2) hdq_op.validN),
              b', hb', hnlf, hr8, ?_⟩
            cases dq2 with
            | discard =>
              cases dq with
              | discard => exact hperm
              | own _ | ownDiscard _ =>
                change ms.shared.mem.perm x = some Perm.rw at hperm
                change (ms.shared.mem.perm x).r = true; rw [hperm]; rfl
            | own _ | ownDiscard _ => cases dq <;> exact hperm
      · have hf2 : f2.linux.dataMem x = none := by
          change (fragPtsTo addr .discard bs).dataMem x = none
          simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
        have hf1 : f1.linux.dataMem x = none := by
          change (fragPtsTo addr dq bs).dataMem x = none
          simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
        rw [hf2] at hc
        exact hdata x c (by change f1.linux.dataMem x • bf.linux.dataMem x = some c; rw [hf1]; exact hc)
    · have heq : f2.linux.dataMem x = f1.linux.dataMem x := by
        change (fragPtsTo addr .discard bs).dataMem x = (fragPtsTo addr dq bs).dataMem x
        simp only [fragPtsTo, hlen, ↓reduceIte]
      rw [heq] at hc
      exact hdata x c hc
  · intro hm; obtain ⟨htp, hdit, hexcl⟩ := hconc hm
    exact ⟨fun t => by have := htp t; rw [← hth_t t] at this; exact this,
           fun t hne => by rw [hth_t t] at hne ⊢; exact hdit t hne,
           fun t => by have := hexcl t; rw [← hth_t t] at this; exact this⟩
  · intro hm
    have h := htot hm
    cases mode with
    | conc => exact False.elim hm
    | total => intro t ts hts; rw [hth_t t]; exact h t ts hts
    | totalMon mons =>
      intro t
      have ht := h t
      cases hfind : mons.find? (fun p => p.1 == t) with
      | some p => rw [hfind] at ht; rw [hth_t t]; exact ht
      | none => rw [hfind] at ht; intro ts hts; rw [hth_t t]; exact ht ts hts
  · rcases hfpcr.2.2 with ⟨hm_hw, hzva, hcl⟩
    refine ⟨?_, hzva, hcl⟩
    cases mode with
    | conc =>
      rcases hm_hw with ⟨h1, h2, h3, h4⟩
      exact ⟨fun t => by rw [hth_t t]; exact h1 t,
             fun t ts hts => by rw [hth_t t]; exact h2 t ts hts,
             fun t => by rw [hth_t t]; exact h3 t,
             fun t => by rw [hth_t t]; exact h4 t⟩
    | total | totalMon _ =>
      exact ⟨fun t ts hts => by rw [hth_t t]; exact hm_hw.1 t ts hts,
             fun t => by rw [hth_t t]; exact hm_hw.2 t⟩

public theorem ptsToBytes_persist {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : Iris.DFrac) (bs : List (BitVec 8)) :
    ptsToBytes (Extra := Extra) addr dq bs ⊢ |==> ptsToBytes addr .discard bs := by
  rw [ptsToBytes_eq, ptsToBytes_eq, ownMtFrag_eq, ownMtFrag_eq]
  exact ownUCMRA_update 2 MachineGName (mtMachine_discard_ptsToBytes addr dq bs)

public theorem ptsTo32_persist {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : Iris.DFrac) (v : BitVec 32) :
    ptsTo32 (Extra := Extra) addr dq v ⊢ |==> ptsTo32 addr .discard v := by
  rw [ptsTo32_eq, ptsTo32_eq, ownMtFrag_eq, ownMtFrag_eq]
  exact ownUCMRA_update 2 MachineGName (mtMachine_discard_ptsToBytes addr dq (leBytes32 v))

public theorem ptsTo64_persist {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : Iris.DFrac) (v : BitVec 64) :
    ptsTo64 (Extra := Extra) addr dq v ⊢ |==> ptsTo64 addr .discard v := by
  rw [ptsTo64_eq_atTid mainTid, ptsTo64_eq_atTid mainTid, ownMtFrag_eq, ownMtFrag_eq]
  exact ownUCMRA_update 2 MachineGName (mtMachine_discard_ptsToBytes addr dq (leBytes64 v))

/-! ## 2. `CodeAtom` Pure, `ADRP+ADD`, `BL`, and `B` Stepping Rules -/

public theorem wpStop_pure_step {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc pc' : BitVec 64} {word : BitVec 32} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb')) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E pc := by
  have hstep := ProofLib.Arm64.Concurrent.Lib.Ipm.wpStop_step_pure_ipm
    (Extra := Extra) (prog := prog) (stop := stop) (tid := tid) (E := E) halign heval
  refine BI.emp_sep.mpr.trans ((BI.sep_mono_left hstep).trans ?_)
  mt_start as ⟨hstep', ⟨#hcw, ⟨#htr, ⟨hreg, hK⟩⟩⟩⟩
  mt_specialize hstep' with hcw hreg htr
  mt_apply hstep'
  mt_intro _ hreg'
  mt_apply hK
  mt_exact hreg'

public theorem wpStop_pure_step_lc {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc pc' : BitVec 64} {word : BitVec 32} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb')) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E pc := by
  have hstep := ProofLib.Arm64.Concurrent.Lib.Ipm.wpStop_step_pure_ipm
    (Extra := Extra) (prog := prog) (stop := stop) (tid := tid) (E := E) halign heval
  refine BI.emp_sep.mpr.trans ((BI.sep_mono_left hstep).trans ?_)
  mt_start as ⟨hstep', ⟨#hcw, ⟨#htr, ⟨hreg, hK⟩⟩⟩⟩
  mt_specialize hstep' with hcw hreg htr
  mt_apply hstep'
  mt_exact hK

public theorem wpStop_pure_step_later {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {pc pc' : BitVec 64} {word : BitVec 32} {rb rb' : MachineRegs} {L : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb')) :
    iprop(codeWord (Extra := Extra) pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ▷ L ∗
          (L -∗ regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E pc := by
  have hstep := ProofLib.Arm64.Concurrent.Lib.Ipm.wpStop_step_pure_later_ipm
    (Extra := Extra) (prog := prog) (stop := stop) (tid := tid) (E := E) halign heval
  refine BI.emp_sep.mpr.trans ((BI.sep_mono_left hstep).trans ?_)
  mt_start as ⟨hstep', ⟨#hcw, ⟨#htr, ⟨hreg, ⟨hL, hK⟩⟩⟩⟩⟩
  mt_specialize hstep' with hcw hreg htr
  mt_apply hstep'
  mt_next
  mt_intro _ hreg'
  mt_specialize hK with hL hreg'
  mt_exact hK

public theorem mod4_atom_off {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign_atom : atom.align % 4 = 0) (hoff : off % 4 = 0) :
    (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 := by
  obtain ⟨_, _, hal, _, _⟩ := codeAtomRealizesSlice_bounds hreal
  have hmax4 : Nat.max atom.align 4 % 4 = 0 := by
    change (if atom.align ≤ 4 then 4 else atom.align) % 4 = 0
    split <;> omega
  have hbase4 : (pl.atomAddr atom.id).toNat % 4 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hmax4) (Nat.dvd_of_mod_eq_zero hal))
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hmod1 : ((pl.atomAddr atom.id).toNat + off % 2 ^ 64) % 2 ^ 64 % 4 =
      ((pl.atomAddr atom.id).toNat + off % 2 ^ 64) % 4 :=
    Nat.mod_mod_of_dvd _ ⟨2 ^ 62, by decide⟩
  rw [hmod1]
  have hoff_mod : (off % 2 ^ 64) % 4 = 0 := by
    rw [Nat.mod_mod_of_dvd _ ⟨2 ^ 62, by decide⟩]; exact hoff
  omega

private theorem leBytes32_word32OfBytesLE_eq {bs : List (BitVec 8)} {off : Nat}
    (hfit : off + 4 ≤ bs.length) :
    (bs.drop off).take 4 = leBytes32 (Arm64.word32OfBytesLE bs off) :=
  (AtomSep.Pure.leBytes32_word32OfBytesLE hfit).symm

public theorem codeWord_of_codeAtom_word {Extra : Nat → Iris.GFunctor}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {w : BitVec 32}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hfit : off + 4 ≤ atom.bytes.length)
    (hw : Arm64.word32OfBytesLE slice off = w) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ⊢
      codeWord (pl.atomAddr atom.id + BitVec.ofNat 64 off) w := by
  obtain ⟨_, hsl, _, hbd, _⟩ := codeAtomRealizesSlice_bounds hreal
  have hfit' : off + 4 ≤ slice.length := by omega
  have hle : slice.length ≤ 2 ^ 64 := by omega
  have htak : (slice.drop off).take 4 = leBytes32 w := by
    rw [← hw]; exact leBytes32_word32OfBytesLE_eq hfit'
  exact codeWord_of_fragCodeAt_offset hfit' hle htak

public theorem codeWord_of_codeAtom_noReloc {Extra : Nat → Iris.GFunctor}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {w : BitVec 32}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hoff_align : off % 4 = 0)
    (hfit : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (hw : Arm64.word32OfBytesLE atom.bytes off = w) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ⊢
      codeWord (pl.atomAddr atom.id + BitVec.ofNat 64 off) w := by
  have hslice_w := codeAtomRealizesSlice_noReloc hreal hoff_align hfit hnone
  rw [hw] at hslice_w
  exact codeWord_of_codeAtom_word hreal hfit hslice_w

public theorem evalPureWord?_of_dec {pc pc' : BitVec 64} {w : BitVec 32} {inst : Arm64.Instr}
    {rb rb' : MachineRegs}
    (hdec : Arm64.decode w = some inst)
    (hpure : isPureRegInstr inst = true)
    (heval : AtomSep.evalPureInstr? pc inst rb = some (pc', rb')) :
    evalPureWord? pc w rb = some (pc', rb') := by
  unfold evalPureWord?; rw [hdec]; simp [hpure, heval]

public theorem wpStop_codeAtom_pure {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {w : BitVec 32} {pc' : BitVec 64} {rb rb' : MachineRegs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign_atom : atom.align % 4 = 0) (hoff_align : off % 4 = 0)
    (hfit : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (heval : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off) w rb = some (pc', rb')) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 off) := by
  mt_start as ⟨#hcode, ⟨#htr, ⟨hreg, hK⟩⟩⟩
  have hcw := codeWord_of_codeAtom_noReloc (Extra := Extra) hreal hoff_align hfit hnone hw
  mt_apply wpStop_pure_step (mod4_atom_off hreal halign_atom hoff_align) heval
  mt_splitl []; · mt_apply hcw; mt_exact hcode
  mt_splitl []; · mt_exact htr
  mt_frame

public theorem wpStop_codeAtom_pure_lc {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {w : BitVec 32} {pc' : BitVec 64} {rb rb' : MachineRegs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign_atom : atom.align % 4 = 0) (hoff_align : off % 4 = 0)
    (hfit : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (heval : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off) w rb = some (pc', rb')) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 off) := by
  mt_start as ⟨#hcode, ⟨#htr, ⟨hreg, hK⟩⟩⟩
  have hcw := codeWord_of_codeAtom_noReloc (Extra := Extra) hreal hoff_align hfit hnone hw
  mt_apply wpStop_pure_step_lc (mod4_atom_off hreal halign_atom hoff_align) heval
  mt_splitl []; · mt_apply hcw; mt_exact hcode
  mt_splitl []; · mt_exact htr
  mt_frame

public theorem wpStop_codeAtom_pure_later {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {w : BitVec 32} {pc' : BitVec 64} {rb rb' : MachineRegs} {L : MtIPropFor Extra}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign_atom : atom.align % 4 = 0) (hoff_align : off % 4 = 0)
    (hfit : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (heval : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off) w rb = some (pc', rb')) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗ ▷ L ∗
          (L -∗ regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 off) := by
  mt_start as ⟨#hcode, ⟨#htr, ⟨hreg, ⟨hL, hK⟩⟩⟩⟩
  have hcw := codeWord_of_codeAtom_noReloc (Extra := Extra) hreal hoff_align hfit hnone hw
  mt_apply wpStop_pure_step_later (L := L) (mod4_atom_off hreal halign_atom hoff_align) heval
  mt_splitl []; · mt_apply hcw; mt_exact hcode
  mt_splitl []; · mt_exact htr
  mt_frame

public theorem wpStop_codeAtom_adrpAdd {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {rd : BitVec 32} {r1 : RelocSite} {reg : Reg}
    {target : BitVec 64} {rb : MachineRegs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign_atom : atom.align % 4 = 0)
    (hpair : relaxableAdrpAddAt atom off = some (rd, r1))
    (hw0_mask : Arm64.word32OfBytesLE atom.bytes off &&& 0x9f000000#32 = 0x90000000#32)
    (hw1_mask : Arm64.word32OfBytesLE atom.bytes (off + 4) &&& 0xffc00000#32 = 0x91000000#32)
    (hreg_adrp : Reg.fromZRBits ((Arm64.word32OfBytesLE atom.bytes off).extractLsb' 0 5) = reg)
    (hreg_add_rd : Reg.fromSPBits ((Arm64.word32OfBytesLE atom.bytes (off + 4)).extractLsb' 0 5) = reg)
    (hreg_add_rn : Reg.fromSPBits ((Arm64.word32OfBytesLE atom.bytes (off + 4)).extractLsb' 5 5) = reg)
    (hreg_adr : Reg.fromZRBits ((adrTemplate rd).extractLsb' 0 5) = reg)
    (hadr_mask : adrTemplate rd &&& 0x9f000000#32 = 0x10000000#32)
    (hrn_ne_xzr : reg ≠ .xzr)
    (htgt : pl.resolveTarget r1.target r1.addend = target) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid (rb.writeReg64 reg target) -∗
            wpStop prog stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8)))) ⊢
      wpStop prog stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 off) := by
  have hinfo := codeAtomRealizesSlice_adrpAdd hreal hpair
  dsimp only at hinfo
  obtain ⟨hoff_al, hfit8, hcases⟩ := hinfo
  rw [htgt] at hcases
  have hal0 := mod4_atom_off hreal halign_atom hoff_al
  have hpc4 : pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64 =
      pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) := by bv_omega
  have hal4 : (pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64).toNat % 4 = 0 := by
    rw [hpc4]; exact mod4_atom_off hreal halign_atom (by omega)
  have hpc8 : pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64 + 4#64 =
      pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8) := by bv_omega
  mt_start as ⟨#hcode, ⟨#htr, ⟨hreg, hK⟩⟩⟩
  rcases hcases with ⟨hadrp_rng, hw0_eq, hw1_eq⟩ | ⟨hadr_rng, hw0_eq, hw1_eq⟩
  · have hcw0 := codeWord_of_codeAtom_word (Extra := Extra) hreal (by omega) hw0_eq
    have hcw1 : ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ⊢
        codeWord (pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64)
          (Arm64.Obj.lo12Word 0 (Arm64.word32OfBytesLE atom.bytes (off + 4)) target) :=
      (codeWord_of_codeAtom_word (Extra := Extra) hreal (by omega) hw1_eq).trans
        (entails_of_ac (congrArg (fun a => codeWord (Extra := Extra) a _) hpc4.symm))
    have hdec0 := AtomSep.decode_adrpWord hw0_mask hadrp_rng
    rw [hreg_adrp] at hdec0
    have heval0 : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (Arm64.Obj.adrpWord (Arm64.word32OfBytesLE atom.bytes off)
          (pl.atomAddr atom.id + BitVec.ofNat 64 off) target) rb =
        some (pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64, rb.writeReg64 reg (Arm64.Obj.pageOf target)) :=
      evalPureWord?_of_dec hdec0 rfl (AtomSep.evalPureInstr?_adrp _ target reg rb)
    have hdec1 := AtomSep.decode_addLo12Word (target := target) hw1_mask
    rw [hreg_add_rd, hreg_add_rn] at hdec1
    have hread_w : (rb.writeReg64 reg (Arm64.Obj.pageOf target)).readReg64 reg = Arm64.Obj.pageOf target := by
      cases reg with
      | gpr idx =>
        have hlt31 : idx.toNat < 31 := by
          unfold Reg.fromZRBits at hreg_adrp
          split at hreg_adrp
          · cases hreg_adrp
          · injection hreg_adrp with heq; subst heq; rename_i hne
            have h32 := ((Arm64.word32OfBytesLE atom.bytes off).extractLsb' 0 5).isLt
            have hne31 : ((Arm64.word32OfBytesLE atom.bytes off).extractLsb' 0 5).toNat ≠ 31 := by
              intro h31; exact hne (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by simpa using h31)))
            omega
        simp only [MachineRegs.writeReg64, MachineRegs.readReg64, MachineRegs.writeGpr, MachineRegs.readGpr]
        revert hlt31
        generalize idx.toNat = k
        intro hlt31
        match k, hlt31 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _
        | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _
        | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ => rfl
        | _ + 31, hlt => omega
      | sp => rfl
      | xzr => exact absurd rfl hrn_ne_xzr
    have hww : (rb.writeReg64 reg (Arm64.Obj.pageOf target)).writeReg64 reg
        (Arm64.Obj.pageOf target + (target &&& 0xfff#64)) = rb.writeReg64 reg target := by
      have hsum : Arm64.Obj.pageOf target + (target &&& 0xfff#64) = target := by
        simpa [Arm64.Obj.lo12Of] using AtomSep.pageOf_add_lo12Of target
      rw [hsum]
      cases reg with
      | gpr idx =>
        simp only [MachineRegs.writeReg64, MachineRegs.writeGpr]
        generalize idx.toNat = k
        match k with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
        | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 => rfl
        | _ + 31 => rfl
      | sp => rfl
      | xzr => rfl
    have heval1 : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64)
        (Arm64.Obj.lo12Word 0 (Arm64.word32OfBytesLE atom.bytes (off + 4)) target)
        (rb.writeReg64 reg (Arm64.Obj.pageOf target)) =
        some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8), rb.writeReg64 reg target) := by
      refine evalPureWord?_of_dec hdec1 rfl ?_
      rw [AtomSep.evalPureInstr?_addLo12, hread_w, hww, hpc8]
    mt_apply wpStop_pure_step hal0 heval0
    mt_splitl []; · mt_apply hcw0; mt_exact hcode
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_intro hreg1
    mt_apply wpStop_pure_step hal4 heval1
    mt_splitl []; · mt_apply hcw1; mt_exact hcode
    mt_splitl []; · mt_exact htr
    mt_frame
  · have hcw0 := codeWord_of_codeAtom_word (Extra := Extra) hreal (by omega) hw0_eq
    have hcw1 : ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ⊢
        codeWord (pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64)
          (Arm64.Obj.adrWord (adrTemplate rd) (pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64) target) :=
      (codeWord_of_codeAtom_word (Extra := Extra) hreal (by omega) hw1_eq).trans
        (entails_of_ac (congrArg (fun a => codeWord (Extra := Extra) a _) hpc4.symm))
    have heval0 : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off) nopWord rb =
        some (pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64, rb) :=
      evalPureWord?_of_dec AtomSep.decode_nopWord rfl (AtomSep.evalPureInstr?_nop _ rb)
    have hdec1 := AtomSep.decode_adrWord hadr_mask hadr_rng
    rw [hreg_adr] at hdec1
    have heval1 : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64)
        (Arm64.Obj.adrWord (adrTemplate rd) (pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64) target) rb =
        some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8), rb.writeReg64 reg target) := by
      refine evalPureWord?_of_dec hdec1 rfl ?_
      rw [AtomSep.evalPureInstr?_adr, hpc8]
    mt_apply wpStop_pure_step hal0 heval0
    mt_splitl []; · mt_apply hcw0; mt_exact hcode
    mt_splitl []; · mt_exact htr
    mt_splitl [hreg]; · mt_exact hreg
    mt_intro hreg1
    mt_apply wpStop_pure_step hal4 heval1
    mt_splitl []; · mt_apply hcw1; mt_exact hcode
    mt_splitl []; · mt_exact htr
    mt_frame

public theorem wpStop_codeAtom_bl {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {r : RelocSite} {dest : BitVec 64} {rb : MachineRegs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign_atom : atom.align % 4 = 0)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hkind : r.kind = .call26)
    (hnp : isInRelaxablePair atom off = false)
    (hdef : pl.isUndefWeakTarget r.target = false)
    (hnoven : pl.veneerAt atom.id off = none)
    (hw_mask : Arm64.word32OfBytesLE atom.bytes off &&& 0xfc000000#32 = 0x94000000#32)
    (hdest : pl.resolveTarget r.target r.addend = dest) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid { rb with x30 := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) } -∗
            wpStop prog stop tid E dest)) ⊢
      wpStop prog stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 off) := by
  have hsr := codeAtomRealizesSlice_singleReloc hreal hrel hnp
  dsimp only at hsr
  obtain ⟨hoff_al, hfit, hsrw, _⟩ := hsr
  simp only [singleRelocRealizesWord, hkind, hdef, hnoven, hdest, Bool.false_eq_true, ↓reduceIte,
    Option.getD_none, Bool.and_eq_true, beq_iff_eq, branchInRangeBV_iff] at hsrw
  obtain ⟨hrng, hweq⟩ := hsrw
  have hdec := AtomSep.decode_branchWord_bl hw_mask hrng
  have hpc4 : pl.atomAddr atom.id + BitVec.ofNat 64 off + 4#64 =
      pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) := by bv_omega
  have heval : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (Arm64.Obj.branchWord (Arm64.word32OfBytesLE atom.bytes off)
        (pl.atomAddr atom.id + BitVec.ofNat 64 off) dest) rb =
      some (dest, { rb with x30 := pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) }) := by
    refine evalPureWord?_of_dec hdec rfl ?_
    rw [AtomSep.evalPureInstr?_branch_bl, hpc4]
  mt_start as ⟨#hcode, ⟨#htr, ⟨hreg, hK⟩⟩⟩
  have hcw := codeWord_of_codeAtom_word (Extra := Extra) hreal hfit hweq
  mt_apply wpStop_pure_step (mod4_atom_off hreal halign_atom hoff_al) heval
  mt_splitl []; · mt_apply hcw; mt_exact hcode
  mt_splitl []; · mt_exact htr
  mt_frame

public theorem wpStop_codeAtom_b {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {off : Nat} {r : RelocSite} {dest : BitVec 64} {rb : MachineRegs}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign_atom : atom.align % 4 = 0)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hkind : r.kind = .jump26)
    (hnp : isInRelaxablePair atom off = false)
    (hdef : pl.isUndefWeakTarget r.target = false)
    (hnoven : pl.veneerAt atom.id off = none)
    (hw_mask : Arm64.word32OfBytesLE atom.bytes off &&& 0xfc000000#32 = 0x14000000#32)
    (hdest : pl.resolveTarget r.target r.addend = dest) :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ∗
          erasedTrace ∗ regsOwnAt tid rb ∗
          (regsOwnAt tid rb -∗ wpStop prog stop tid E dest)) ⊢
      wpStop prog stop tid E (pl.atomAddr atom.id + BitVec.ofNat 64 off) := by
  have hsr := codeAtomRealizesSlice_singleReloc hreal hrel hnp
  dsimp only at hsr
  obtain ⟨hoff_al, hfit, hsrw, _⟩ := hsr
  simp only [singleRelocRealizesWord, hkind, hdef, hnoven, hdest, Bool.false_eq_true, ↓reduceIte,
    Option.getD_none, Bool.and_eq_true, beq_iff_eq, branchInRangeBV_iff] at hsrw
  obtain ⟨hrng, hweq⟩ := hsrw
  have hdec := AtomSep.decode_branchWord_b hw_mask hrng
  have heval : evalPureWord? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (Arm64.Obj.branchWord (Arm64.word32OfBytesLE atom.bytes off)
        (pl.atomAddr atom.id + BitVec.ofNat 64 off) dest) rb =
      some (dest, rb) :=
    evalPureWord?_of_dec hdec rfl (AtomSep.evalPureInstr?_branch_b _ dest rb)
  mt_start as ⟨#hcode, ⟨#htr, ⟨hreg, hK⟩⟩⟩
  have hcw := codeWord_of_codeAtom_word (Extra := Extra) hreal hfit hweq
  mt_apply wpStop_pure_step (mod4_atom_off hreal halign_atom hoff_al) heval
  mt_splitl []; · mt_apply hcw; mt_exact hcode
  mt_splitl []; · mt_exact htr
  mt_frame

/-! ## 3. Pure List, Permutation, and Treiber Arithmetic Helpers -/

/-- Head index encoding of a node-index list (`tsEmpty` for empty, `ofNat 32 k` for `k :: _`). -/
@[expose] public def listHeadIdx : List Nat → BitVec 32
  | [] => tsEmpty
  | k :: _ => BitVec.ofNat 32 k

/-- Every node in `xs` points (in `nexts`) to the head of the remainder of `xs`. -/
@[expose] public def ChainOk (nexts : List (BitVec 32)) : List Nat → Prop
  | [] => True
  | k :: rest => nexts.getD k 0#32 = listHeadIdx rest ∧ ChainOk nexts rest

/-- Sum of a `Fin n → Nat` function. -/
@[expose] public def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + sumFin n (fun i => f i.succ)

public theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFin, ih]

public theorem sumFin_inc {n : Nat} (f : Fin n → Nat) (w : Fin n) :
    sumFin n (fun i => if i = w then f i + 1 else f i) = sumFin n f + 1 := by
  induction n with
  | zero => exact Fin.elim0 w
  | succ k ih =>
    cases w using Fin.cases with
    | zero =>
      simp only [sumFin, ↓reduceIte]
      have htail : (fun i : Fin k => if i.succ = (0 : Fin (k + 1)) then f i.succ + 1 else f i.succ) =
          (fun i : Fin k => f i.succ) := by
        funext i; simp [Fin.succ_ne_zero]
      rw [htail]; omega
    | succ w' =>
      have hne0 : (0 : Fin (k + 1)) ≠ w'.succ := (Fin.succ_ne_zero w').symm
      simp only [sumFin, hne0, ↓reduceIte]
      have htail : (fun i : Fin k => if i.succ = w'.succ then f i.succ + 1 else f i.succ) =
          (fun i : Fin k => if i = w' then f i.succ + 1 else f i.succ) := by
        funext i; simp [Fin.succ_inj]
      rw [htail, ih (fun i => f i.succ) w']; omega

public theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFin, h 0, ih (fun i => h i.succ)]

public theorem listHeadIdx_ne_tsEmpty_of_lt {k : Nat} {rest : List Nat} (hk : k < 2 ^ 32 - 1) :
    listHeadIdx (k :: rest) ≠ tsEmpty := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  simp [listHeadIdx, tsEmpty] at h1
  omega

public theorem listHeadIdx_eq_tsEmpty_iff {xs : List Nat} (hbound : ∀ k ∈ xs, k < 2 ^ 32 - 1) :
    listHeadIdx xs = tsEmpty ↔ xs = [] := by
  cases xs with
  | nil => simp [listHeadIdx]
  | cons k rest =>
    simp only [reduceCtorEq, iff_false]
    exact listHeadIdx_ne_tsEmpty_of_lt (hbound k (by simp))

private theorem bv64_hi32_mask_bit :
    ∀ k : Fin 64, (0xffffffff00000000#64 : BitVec 64)[k.1]'k.2 = decide (32 ≤ k.1) := by
  decide

private theorem bv64_hi32_eq (old : BitVec 64) :
    old &&& 0xffffffff00000000#64 = (tsTag old).zeroExtend 64 <<< 32 := by
  ext i hi
  simp only [tsTag, BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
  rw [bv64_hi32_mask_bit ⟨i, hi⟩]
  by_cases h : i < 32
  · have hge : ¬ (32 ≤ i) := by omega
    simp [h, hge]
  · have hge : 32 ≤ i := by omega
    have hlt32 : i - 32 < 32 := by omega
    have hadd : 32 + (i - 32) = i := by omega
    simp [h, hge, BitVec.truncate, BitVec.getLsbD_ushiftRight,
      hlt32, hadd, BitVec.getLsbD_eq_getElem hi]

private theorem bv64_shift32_or_lo32 (a b : BitVec 32) :
    (a.zeroExtend 64 <<< 32) ||| b.zeroExtend 64 = (a.zeroExtend 64 <<< 32) + b.zeroExtend 64 := by
  have hand : (a.zeroExtend 64 <<< 32) &&& b.zeroExtend 64 = 0#64 := by
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
      BitVec.getElem_zero]
    by_cases h : i < 32
    · simp [h]
    · have hlt : b.toNat < 2 ^ i :=
        Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 ≤ i))
      simp [h, BitVec.getLsbD, Nat.testBit_lt_two_pow hlt]
  exact (BitVec.add_eq_or_of_and_eq_zero _ _ hand).symm

private theorem bv64_shift32_add_one (a : BitVec 32) :
    (a.zeroExtend 64 <<< 32) + 0x100000000#64 = (a + 1#32).zeroExtend 64 <<< 32 := by
  apply BitVec.eq_of_toNat_eq
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have h264 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by rfl
  have h1s : (0x100000000#64 : BitVec 64).toNat = 1 * 2 ^ 32 := by decide
  have h1 : (a.zeroExtend 64 <<< 32).toNat = a.toNat * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    rw [h264]; exact Nat.mul_lt_mul_of_pos_right ha (by decide)
  have h2 : ((a + 1#32).zeroExtend 64 <<< 32).toNat = ((a.toNat + 1) % 2 ^ 32) * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt : (a.toNat + 1 % 2 ^ 32) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    rw [show (1 % 2 ^ 32 : Nat) = 1 by rfl, Nat.mod_eq_of_lt (by omega : (a.toNat + 1) % 2 ^ 32 < 2 ^ 64),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    rw [h264]; exact Nat.mul_lt_mul_of_pos_right hlt (by decide)
  rw [BitVec.toNat_add, h1, h1s, h2, h264, ← Nat.add_mul, Nat.mul_mod_mul_right]

public theorem tsPack_push_arith (old : BitVec 64) (idx : BitVec 32) :
    (old &&& 0xffffffff00000000#64) + (idx.zeroExtend 64 ||| 0x100000000#64) =
      tsPack (tsTag old + 1#32) idx := by
  unfold tsPack
  rw [bv64_hi32_eq old]
  have h1 : idx.zeroExtend 64 ||| 0x100000000#64 = 0x100000000#64 + idx.zeroExtend 64 := by
    rw [BitVec.or_comm]
    simpa using bv64_shift32_or_lo32 1#32 idx
  rw [h1, ← BitVec.add_assoc, bv64_shift32_add_one, ← bv64_shift32_or_lo32]

public theorem tsPack_pop_arith (old : BitVec 64) (nxt : BitVec 32) :
    ((old &&& 0xffffffff00000000#64) ||| nxt.zeroExtend 64) + 0x100000000#64 =
      tsPack (tsTag old + 1#32) nxt := by
  unfold tsPack
  rw [bv64_hi32_eq old, bv64_shift32_or_lo32, BitVec.add_assoc, BitVec.add_comm (nxt.zeroExtend 64),
    ← BitVec.add_assoc, bv64_shift32_add_one, ← bv64_shift32_or_lo32]

public theorem nodup_length_le_of_lt {xs : List Nat} {n : Nat}
    (hnd : xs.Nodup) (hlt : ∀ k ∈ xs, k < n) : xs.length ≤ n := by
  have hsub : ∀ x ∈ xs, x ∈ List.range n := fun x hx => List.mem_range.mpr (hlt x hx)
  have hle : xs.length ≤ (List.range n).length := by
    have : ∀ (l1 l2 : List Nat), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
      intro l1
      induction l1 with
      | nil => intros; simp
      | cons a rest ih =>
        intro l2 hnd1 hsub1
        have ha : a ∈ l2 := hsub1 a (by simp)
        obtain ⟨l2a, l2b, rfl⟩ := List.append_of_mem ha
        have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd1).2
        have hna : a ∉ rest := (List.nodup_cons.mp hnd1).1
        have hsub_r : ∀ x ∈ rest, x ∈ l2a ++ l2b := by
          intro x hx
          have hx' := hsub1 x (by simp [hx])
          simp only [List.mem_append, List.mem_cons] at hx' ⊢
          rcases hx' with h1 | rfl | h2
          · exact Or.inl h1
          · exact absurd hx hna
          · exact Or.inr h2
        have := ih (l2a ++ l2b) hnd_r hsub_r
        simp at this ⊢; omega
    exact this xs (List.range n) hnd hsub
  simpa using hle

public theorem perm_range_of_nodup_lt_length {xs : List Nat} {n : Nat}
    (hnd : xs.Nodup) (hlt : ∀ k ∈ xs, k < n) (hlen : xs.length = n) :
    xs.Perm (List.range n) := by
  have hmem_all : ∀ k, k ∈ List.range n → k ∈ xs := by
    intro k hk
    exact Classical.byContradiction fun hnk => by
      have hnd' : (k :: xs).Nodup := List.nodup_cons.mpr ⟨hnk, hnd⟩
      have hlt' : ∀ x ∈ k :: xs, x < n := by
        intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact List.mem_range.mp hk
        · exact hlt x hx'
      have hle := nodup_length_le_of_lt hnd' hlt'
      simp only [List.length_cons, hlen] at hle
      exact Nat.not_succ_le_self n hle
  exact (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun k =>
    ⟨fun hk => List.mem_range.mpr (hlt k hk), hmem_all k⟩

public theorem perm_range_of_nodup_lt_mem {xs : List Nat} {n : Nat}
    (hnd : xs.Nodup) (hlt : ∀ k ∈ xs, k < n) (hmem : ∀ k < n, k ∈ xs) :
    xs.Perm (List.range n) :=
  (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun k =>
    ⟨fun hk => List.mem_range.mpr (hlt k hk), fun hk => hmem k (List.mem_range.mp hk)⟩

public theorem sumU64_perm {l1 l2 : List (BitVec 64)} (hp : l1.Perm l2) :
    sumU64 l1 = sumU64 l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumU64_cons, ih]
  | swap x y l => simp only [sumU64_cons]; bv_omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

public theorem xorU64_perm {l1 l2 : List (BitVec 64)} (hp : l1.Perm l2) :
    xorU64 l1 = xorU64 l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [xorU64_cons, ih]
  | swap x y l =>
    simp only [xorU64_cons]
    rw [← BitVec.xor_assoc, BitVec.xor_comm y x, BitVec.xor_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStack
