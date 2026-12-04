/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.BytesOps
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePrologue

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT loopT_zero loopT_succ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one shift_one_lt
  shift_mask_full shift_mask_full_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length fits_64)
open Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse (rW rMask rPtr rBuf rRem
  rEnd rPos rDepth rMode rAcc rShift t1 t2 t3 SmBufSync ite_true_det1 ite_false_detP)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (spqrMInit SliceChain)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse (det_loopBlock rowOf
  encMT encCtx unkWtEntry keyTableCell rowMeta126 rowFlagSlot KeyTableAt MsgStkMem isV1ScalarSlot
  SpqrV1MemRel SpqrCoreInv SpqrStateInv spqrMInit_inv spqrMInit_targetCtxInv spqrMInit_fusedInv
  spqrAuthInv spqrUcSliceInv spqrUcSliceSum proHdr proZ8 proZ9 proZLoop proMeta proMaskSetupA
  proMaskSetupB proMaskInit proWriteUnk proInnerPre proInnerIte proInnerPost proInnerBody
  proInner15 proOuterMid proOuterPost proOuterBody proOuter21 proRow3Pre proRow3Body proRow3Lp
  proRow3 proPatch1 proPatch2 proPatch3 proPatch4 proPatch5 proPatch6 proPatch7 proPatch8
  proPatch9 proPatch10 proPatch11 proPatch12 proPatch13 proPatch14 proPatch15 proPatch16
  proPatchAll proPatchRest proSetup proFin spqrPrologue)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore (
  AvoidRegs execs_avoidRegs execs_noStore detVacEx)

/-! ## 1. Sequencing, bitmask, and base-table definitions -/

section Helpers

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem seq_ex {o la lb l tA tB t : Nat} {Pre Mid Post : RAMCfg numRegs → Prop}
    (hA : ∃ gA, DetB (spec := spec) w M p o la Pre gA (fun _ c' => Mid c') tA)
    (hB : ∃ gB, DetB (spec := spec) w M p (o + la) lb Mid gB (fun _ c'' => Post c'') tB)
    (hl : la + lb = l := by simp; try omega) (ht : tA + tB ≤ t := by omega) :
    ∃ g, DetB (spec := spec) w M p o l Pre g (fun _ c'' => Post c'') t := by
  subst hl
  obtain ⟨gA, hgA⟩ := hA
  obtain ⟨gB, hgB⟩ := hB
  exact ⟨fun c => gB (gA c),
    ((det_seq hgA hgB) (fun _ _ _ h => h)).mono' (fun _ h => h) (fun _ _ _ h => h.2) ht⟩

private theorem blk_split {o oB : Nat} {a b : List (RAMInstr numRegs)}
    (hb : BlockAt p o (a ++ b)) (ho : o + a.length = oB := by simp; try omega) :
    BlockAt p o a ∧ BlockAt p oB b := by
  subst ho; exact ⟨hb.left, hb.right⟩

private theorem shr_and_one {m j : Nat} :
    ((m >>> j) &&& 1) = if m.testBit j then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_zero]
    cases m.testBit j <;> rfl
  | succ i =>
    rw [Nat.testBit_and]
    have h1 : (1 : Nat).testBit (i + 1) = false :=
      Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
    rw [h1, Bool.and_false]
    cases m.testBit j <;> simp [Nat.zero_testBit, h1]

private theorem shr_succ {m j : Nat} : (m >>> j) >>> 1 = m >>> (j + 1) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← Nat.pow_add]

@[expose] def rowMask (r : Nat) : Nat :=
  [7, 15, 63, 2047, 3, 3, 3, 1, 3, 3, 5, 7, 7, 7, 3, 7, 15, 31, 7, 15, 3].getD r 0

private theorem rowMask_le (r : Nat) : rowMask r ≤ 2047 := by
  unfold rowMask
  by_cases h : r < 21
  · interval_cases r <;> decide
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; decide

@[expose] def baseCell (r key : Nat) : Nat :=
  if key < 8 then 0
  else if (rowMask r).testBit (key / 8 - 1) then 0
  else unkWtEntry (key % 8)

@[expose] def afterRow3Aux (off : Nat) : Nat :=
  if 394 ≤ off ∧ off ≤ 474 ∧ (off - 394) % 8 = 0 then 221 + (off - 394) / 8
  else baseCell (off / 128) (off % 128)

end Helpers

/-! ## 2. Verified symbolic straight-line evaluator for `proPatchAll ++ proPatchRest` -/

section SymEval

inductive SymVal where
  | const (c : Nat)
  | hpOff (c : Nat)
  | auxOff (c : Nat)
  deriving DecidableEq

@[expose] def SymVal.beq : SymVal → SymVal → Bool
  | .const a, .const b => Nat.beq a b
  | .hpOff a, .hpOff b => Nat.beq a b
  | .auxOff a, .auxOff b => Nat.beq a b
  | _, _ => false

private theorem SymVal.eq_of_beq {v1 v2 : SymVal} (h : SymVal.beq v1 v2 = true) : v1 = v2 := by
  cases v1 <;> cases v2 <;> simp [SymVal.beq, Nat.beq_eq] at h <;> subst h <;> rfl

@[expose] def SymVal.eval (hp aux : Nat) : SymVal → Nat
  | .const c => c
  | .hpOff c => hp + c
  | .auxOff c => aux + c

@[expose] def SymVal.wf : SymVal → Bool
  | .const c => Nat.ble c 2700
  | .hpOff c => Nat.ble c 2700
  | .auxOff c => Nat.ble c 2700

private theorem SymVal.fits_of_wf {w hp n : Nat} {v : SymVal}
    (hfit : Fits w (hp + 9 * n + 3200)) (hwf : v.wf = true) :
    Fits w (v.eval hp (hp + 400 + 3 * n)) := by
  cases v <;> simp only [SymVal.wf, Nat.ble_eq] at hwf <;>
    exact fits_mono hfit (by dsimp [SymVal.eval]; omega)

structure SymRegs where
  r0  : Option SymVal := none
  r1  : Option SymVal := none
  r2  : Option SymVal := none
  r3  : Option SymVal := none
  r4  : Option SymVal := none
  r5  : Option SymVal := none
  r6  : Option SymVal := none
  r7  : Option SymVal := none
  r8  : Option SymVal := none
  r9  : Option SymVal := none
  r10 : Option SymVal := none
  r11 : Option SymVal := none
  r12 : Option SymVal := none
  r13 : Option SymVal := none
  r14 : Option SymVal := none
  r15 : Option SymVal := none

@[expose] def SymRegs.get (s : SymRegs) (i : Fin numRegs) : Option SymVal :=
  match i.val with
  | 0 => s.r0 | 1 => s.r1 | 2 => s.r2 | 3 => s.r3
  | 4 => s.r4 | 5 => s.r5 | 6 => s.r6 | 7 => s.r7
  | 8 => s.r8 | 9 => s.r9 | 10 => s.r10 | 11 => s.r11
  | 12 => s.r12 | 13 => s.r13 | 14 => s.r14 | _ => s.r15

@[expose] def SymRegs.set (s : SymRegs) (i : Fin numRegs) (v : SymVal) : SymRegs :=
  match i.val with
  | 0 => { s with r0 := some v } | 1 => { s with r1 := some v }
  | 2 => { s with r2 := some v } | 3 => { s with r3 := some v }
  | 4 => { s with r4 := some v } | 5 => { s with r5 := some v }
  | 6 => { s with r6 := some v } | 7 => { s with r7 := some v }
  | 8 => { s with r8 := some v } | 9 => { s with r9 := some v }
  | 10 => { s with r10 := some v } | 11 => { s with r11 := some v }
  | 12 => { s with r12 := some v } | 13 => { s with r13 := some v }
  | 14 => { s with r14 := some v } | _ => { s with r15 := some v }

private theorem SymRegs.get_set (s : SymRegs) (rd r : Fin numRegs) (v : SymVal) :
    (s.set rd v).get r = if r = rd then some v else s.get r := by
  rcases rd with ⟨d, hd⟩
  rcases r with ⟨q, hq⟩
  simp only [Fin.mk.injEq]
  have hd16 : d < 16 := hd
  have hq16 : q < 16 := hq
  interval_cases d <;> interval_cases q <;> rfl

inductive Trie where
  | empty
  | leaf (v : SymVal)
  | node (l r : Trie)

@[expose] def Trie.get : Nat → Trie → Nat → Option SymVal
  | _, .empty, _ => none
  | 0, .leaf v, _ => some v
  | d + 1, .node l r, k =>
    if Nat.beq (k % 2) 0 then Trie.get d l (k / 2) else Trie.get d r (k / 2)
  | _, _, _ => none

@[expose] def Trie.setM : Nat → Trie → Nat → SymVal → Option Trie
  | 0, _, _, v => some (.leaf v)
  | d + 1, .node l r, k, v =>
    if Nat.beq (k % 2) 0 then
      match Trie.setM d l (k / 2) v with
      | some l' => some (.node l' r)
      | none => none
    else
      match Trie.setM d r (k / 2) v with
      | some r' => some (.node l r')
      | none => none
  | d + 1, _, k, v =>
    if Nat.beq (k % 2) 0 then
      match Trie.setM d .empty (k / 2) v with
      | some l' => some (.node l' .empty)
      | none => none
    else
      match Trie.setM d .empty (k / 2) v with
      | some r' => some (.node .empty r')
      | none => none

private theorem Trie.get_setM : ∀ (d : Nat) {t t' : Trie} {k q : Nat} {v : SymVal},
    Trie.setM d t k v = some t' → k < 2 ^ d → q < 2 ^ d →
    Trie.get d t' q = if q = k then some v else Trie.get d t q
  | 0, _, _, k, q, _, hs, hk, hq => by
    simp only [Trie.setM, Option.some.injEq] at hs; subst hs
    simp [Trie.get, show q = k by omega]
  | d + 1, t, t', k, q, v, hs, hk, hq => by
    have hk2 : k / 2 < 2 ^ d := by rw [Nat.pow_succ] at hk; omega
    have hq2 : q / 2 < 2 ^ d := by rw [Nat.pow_succ] at hq; omega
    have step : ∀ (l r : Trie),
        (if Nat.beq (k % 2) 0 then match Trie.setM d l (k / 2) v with | some l' => some (.node l' r) | none => none
         else match Trie.setM d r (k / 2) v with | some r' => some (.node l r') | none => none) = some t' →
        Trie.get (d + 1) t' q = if q = k then some v else Trie.get (d + 1) (.node l r) q := by
      intro l r h
      by_cases hk0 : k % 2 = 0
      · have hkB : Nat.beq (k % 2) 0 = true := Nat.beq_eq.mpr hk0
        simp only [hkB, ↓reduceIte] at h
        cases hm : Trie.setM d l (k / 2) v with
        | none => simp [hm] at h
        | some l' =>
          simp only [hm, Option.some.injEq] at h; subst h
          by_cases hq0 : q % 2 = 0
          · have hqB : Nat.beq (q % 2) 0 = true := Nat.beq_eq.mpr hq0
            simp only [Trie.get, hqB, ↓reduceIte, Trie.get_setM d hm hk2 hq2]
            by_cases hqk : q = k
            · subst hqk; simp
            · simp [hqk, show q / 2 ≠ k / 2 by omega]
          · have hqB : Nat.beq (q % 2) 0 = false := Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp hq0)
            simp [Trie.get, hqB, show q ≠ k by omega]
      · have hkB : Nat.beq (k % 2) 0 = false := Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp hk0)
        simp only [hkB, Bool.false_eq_true, ↓reduceIte] at h
        cases hm : Trie.setM d r (k / 2) v with
        | none => simp [hm] at h
        | some r' =>
          simp only [hm, Option.some.injEq] at h; subst h
          by_cases hq0 : q % 2 = 0
          · have hqB : Nat.beq (q % 2) 0 = true := Nat.beq_eq.mpr hq0
            simp [Trie.get, hqB, show q ≠ k by omega]
          · have hqB : Nat.beq (q % 2) 0 = false := Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp hq0)
            simp only [Trie.get, hqB, Bool.false_eq_true, ↓reduceIte, Trie.get_setM d hm hk2 hq2]
            by_cases hqk : q = k
            · subst hqk; simp
            · simp [hqk, show q / 2 ≠ k / 2 by omega]
    cases t with
    | node l r => exact step l r hs
    | empty =>
      have := step .empty .empty hs
      simpa [Trie.get] using this
    | leaf _ =>
      have := step .empty .empty hs
      simpa [Trie.get] using this

structure SymState where
  regs   : SymRegs
  hpMem  : Trie
  auxMem : Trie

@[expose] def symAdd (v1 v2 : SymVal) : Option SymVal :=
  match v1, v2 with
  | .const a, .const b => some (.const (a + b))
  | .hpOff a, .const b => some (.hpOff (a + b))
  | .const a, .hpOff b => some (.hpOff (a + b))
  | .auxOff a, .const b => some (.auxOff (a + b))
  | .const a, .auxOff b => some (.auxOff (a + b))
  | _, _ => none

private theorem symAdd_eval {hp aux : Nat} {v1 v2 v : SymVal} (h : symAdd v1 v2 = some v) :
    v.eval hp aux = v1.eval hp aux + v2.eval hp aux := by
  cases v1 <;> cases v2 <;> simp [symAdd] at h <;> subst h <;> dsimp [SymVal.eval] <;> omega

@[expose] def symStep (i : RAMInstr numRegs) (st : SymState) : Option SymState :=
  match i with
  | .const rd c =>
    let v := SymVal.const c
    if v.wf then some { st with regs := st.regs.set rd v } else none
  | .bin .add rd r1 r2 =>
    match st.regs.get r1, st.regs.get r2 with
    | some v1, some v2 =>
      match symAdd v1 v2 with
      | some v => if v.wf then some { st with regs := st.regs.set rd v } else none
      | none => none
    | _, _ => none
  | .bin .mul rd r1 r2 =>
    match st.regs.get r1, st.regs.get r2 with
    | some (.const a), some (.const b) =>
      let v := SymVal.const (a * b)
      if v.wf then some { st with regs := st.regs.set rd v } else none
    | _, _ => none
  | .store ra rv =>
    match st.regs.get ra, st.regs.get rv with
    | some (.hpOff off), some vv =>
      if vv.wf && Nat.ble 119 off && Nat.ble off 129 then
        match Trie.setM 9 st.hpMem off vv with
        | some m' => some { st with hpMem := m' }
        | none => none
      else none
    | some (.auxOff off), some vv =>
      if vv.wf && Nat.ble (off + 1) 2700 then
        match Trie.setM 12 st.auxMem off vv with
        | some m' => some { st with auxMem := m' }
        | none => none
      else none
    | _, _ => none
  | _ => none

@[expose] def symExec : List (RAMInstr numRegs) → SymState → Option SymState
  | [], st => some st
  | i :: is, st =>
    match symStep i st with
    | some st' => symExec is st'
    | none => none

private structure SymMatch (hp n : Nat) (rBase : Fin numRegs → Nat) (mBase : Nat → Nat)
    (st : SymState) (c : RAMCfg numRegs) : Prop where
  reg_match : ∀ r : Fin numRegs,
    match st.regs.get r with
    | some v => c.data.regs r = v.eval hp (hp + 400 + 3 * n) ∧ v.wf = true
    | none => c.data.regs r = rBase r
  mem_out   : ∀ a : Nat,
    (a < hp + 119 ∨ (hp + 129 < a ∧ a < hp + 400 + 3 * n) ∨ (hp + 400 + 3 * n) + 2700 ≤ a) →
    c.data.mem a = mBase a
  mem_hp    : ∀ off : Nat, 119 ≤ off → off ≤ 129 →
    c.data.mem (hp + off) = match Trie.get 9 st.hpMem off with
      | some v => v.eval hp (hp + 400 + 3 * n)
      | none => mBase (hp + off)
  mem_aux   : ∀ off : Nat, off < 2700 →
    c.data.mem ((hp + 400 + 3 * n) + off) = match Trie.get 12 st.auxMem off with
      | some v => v.eval hp (hp + 400 + 3 * n)
      | none => mBase ((hp + 400 + 3 * n) + off)

private theorem symStep_sound {w hp n : Nat} {rBase : Fin numRegs → Nat} {mBase : Nat → Nat}
    {i : RAMInstr numRegs} {st st' : SymState} {c : RAMCfg numRegs}
    (hfit : Fits w (hp + 9 * n + 3200))
    (hm : SymMatch hp n rBase mBase st c)
    (hs : symStep i st = some st') :
    Safe w i c ∧ SymMatch hp n rBase mBase st' (exec i c) := by
  have regUpd : ∀ (rd : Fin numRegs) (v : SymVal) (val : Nat) (c' : RAMCfg numRegs),
      c'.data.regs = Function.update c.data.regs rd val → c'.data.mem = c.data.mem →
      val = v.eval hp (hp + 400 + 3 * n) → v.wf = true →
      SymMatch hp n rBase mBase { st with regs := st.regs.set rd v } c' := by
    intro rd v val c' hrEq hmEq hev hwf
    refine ⟨fun r => ?_, fun a h => hmEq ▸ hm.mem_out a h, fun q h1 h2 => hmEq ▸ hm.mem_hp q h1 h2,
      fun q h => hmEq ▸ hm.mem_aux q h⟩
    rw [SymRegs.get_set, hrEq]
    by_cases hr : r = rd
    · subst hr; simp [hev, hwf]
    · simp only [hr, ite_false, Function.update_of_ne hr]; exact hm.reg_match r
  cases i with
  | const rd k =>
    simp only [symStep] at hs; split_ifs at hs with hwf; injection hs with hs'; subst hs'
    exact ⟨SymVal.fits_of_wf hfit hwf, regUpd rd (.const k) k _ (by simp [exec, set_regs]) rfl rfl hwf⟩
  | bin bop rd r1 r2 =>
    cases bop with
    | add =>
      simp only [symStep] at hs
      cases h1 : st.regs.get r1 with | none => simp [h1] at hs | some v1 =>
      cases h2 : st.regs.get r2 with | none => simp [h1, h2] at hs | some v2 =>
      simp only [h1, h2] at hs
      cases ha : symAdd v1 v2 with | none => simp [ha] at hs | some v =>
      simp only [ha] at hs; split_ifs at hs with hwf; injection hs with hs'; subst hs'
      have hr1 := hm.reg_match r1; rw [h1] at hr1
      have hr2 := hm.reg_match r2; rw [h2] at hr2
      have hev : RAMBinOp.eval .add (c.data.regs r1) (c.data.regs r2) = v.eval hp (hp + 400 + 3 * n) := by
        dsimp [RAMBinOp.eval]; rw [hr1.1, hr2.1, ← symAdd_eval ha]
      exact ⟨by simp only [Safe, hev]; exact SymVal.fits_of_wf hfit hwf,
        regUpd rd v _ _ (by simp [exec, set_regs]) rfl hev hwf⟩
    | mul =>
      simp only [symStep] at hs
      cases h1 : st.regs.get r1 with | none => simp [h1] at hs | some v1 =>
      rw [h1] at hs; cases v1 with | hpOff _ | auxOff _ => simp at hs | const a =>
      cases h2 : st.regs.get r2 with | none => simp [h2] at hs | some v2 =>
      rw [h2] at hs; cases v2 with | hpOff _ | auxOff _ => simp at hs | const b =>
      dsimp only at hs; split_ifs at hs with hwf; injection hs with hs'; subst hs'
      have hr1 := hm.reg_match r1; rw [h1] at hr1
      have hr2 := hm.reg_match r2; rw [h2] at hr2
      have hev : RAMBinOp.eval .mul (c.data.regs r1) (c.data.regs r2) = a * b := by
        dsimp [RAMBinOp.eval]; rw [hr1.1, hr2.1]; rfl
      exact ⟨by simp only [Safe, hev]; exact SymVal.fits_of_wf (v := .const (a * b)) hfit hwf,
        regUpd rd (.const (a * b)) _ _ (by simp [exec, set_regs]) rfl hev hwf⟩
    | _ => simp [symStep] at hs
  | store ra rv =>
    simp only [symStep] at hs
    cases ha : st.regs.get ra with | none => simp [ha] at hs | some va =>
    rw [ha] at hs; cases hv : st.regs.get rv with | none => cases va <;> simp [hv] at hs | some vv =>
    rw [hv] at hs
    have hra := hm.reg_match ra; rw [ha] at hra; dsimp only at hra
    have hrv := hm.reg_match rv; rw [hv] at hrv; dsimp only at hrv
    cases va with
    | const _ => simp at hs
    | hpOff off =>
      dsimp only at hs; split_ifs at hs with hcond
      simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
      cases hm9 : Trie.setM 9 st.hpMem off vv with | none => simp [hm9] at hs | some m' =>
      simp only [hm9, Option.some.injEq] at hs; subst hs
      refine ⟨trivial, hm.reg_match,
        fun a hout => by simp only [exec, hra.1, SymVal.eval]; rw [Function.update_of_ne (by omega)]; exact hm.mem_out a hout,
        fun q hq1 hq2 => by
          simp only [exec, hra.1, SymVal.eval]; rw [Trie.get_setM 9 hm9 (by omega) (by omega)]
          by_cases hqk : q = off
          · subst hqk; simp only [ite_true, Function.update_self]; exact hrv.1
          · simp only [hqk, ite_false]; rw [Function.update_of_ne (by omega)]; exact hm.mem_hp q hq1 hq2,
        fun q hq => by simp only [exec, hra.1, SymVal.eval]; rw [Function.update_of_ne (by omega)]; exact hm.mem_aux q hq⟩
    | auxOff off =>
      dsimp only at hs; split_ifs at hs with hcond
      simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
      cases hm12 : Trie.setM 12 st.auxMem off vv with | none => simp [hm12] at hs | some m' =>
      simp only [hm12, Option.some.injEq] at hs; subst hs
      refine ⟨trivial, hm.reg_match,
        fun a hout => by simp only [exec, hra.1, SymVal.eval]; rw [Function.update_of_ne (by omega)]; exact hm.mem_out a hout,
        fun q hq1 hq2 => by simp only [exec, hra.1, SymVal.eval]; rw [Function.update_of_ne (by omega)]; exact hm.mem_hp q hq1 hq2,
        fun q hq => by
          simp only [exec, hra.1, SymVal.eval]; rw [Trie.get_setM 12 hm12 (by omega) (by omega)]
          by_cases hqk : q = off
          · subst hqk; simp only [ite_true, Function.update_self]; exact hrv.1
          · simp only [hqk, ite_false]; rw [Function.update_of_ne (by omega)]; exact hm.mem_aux q hq⟩
  | _ => simp [symStep] at hs

private theorem symExec_sound {w hp n : Nat} {rBase : Fin numRegs → Nat} {mBase : Nat → Nat} :
    ∀ (code : List (RAMInstr numRegs)) {st st' : SymState} {c : RAMCfg numRegs},
      Fits w (hp + 9 * n + 3200) →
      SymMatch hp n rBase mBase st c →
      symExec code st = some st' →
      SafeAll w code c ∧ SymMatch hp n rBase mBase st' (execs code c)
  | [], _, _, _, _, hm, hs => by
    injection hs with hs'; subst hs'; exact ⟨trivial, hm⟩
  | i :: is, st, _, c, hfit, hm, hs => by
    simp only [symExec] at hs
    cases h1 : symStep i st with
    | none => rw [h1] at hs; simp at hs
    | some st1 =>
      rw [h1] at hs
      obtain ⟨hSafe1, hm1⟩ := symStep_sound hfit hm h1
      obtain ⟨hSafeRest, hmRest⟩ := symExec_sound is hfit hm1 hs
      exact ⟨⟨hSafe1, hSafeRest⟩, hmRest⟩

inductive CodeTree where
  | leaf (code : List (RAMInstr numRegs))
  | node (l r : CodeTree)

@[expose] def CodeTree.toList : CodeTree → List (RAMInstr numRegs)
  | .leaf c => c
  | .node l r => l.toList ++ r.toList

@[expose] def CodeTree.len : CodeTree → Nat
  | .leaf c => c.length
  | .node l r => l.len + r.len

private theorem CodeTree.toList_length : ∀ t : CodeTree, t.toList.length = t.len
  | .leaf _ => rfl
  | .node l r => by
    simp [CodeTree.toList, CodeTree.len, CodeTree.toList_length l, CodeTree.toList_length r]

@[expose] def symExecTree : CodeTree → SymState → Option SymState
  | .leaf c, st => symExec c st
  | .node l r, st =>
    match symExecTree l st with
    | some st1 => symExecTree r st1
    | none => none

private theorem execs_append_eq (a b : List (RAMInstr numRegs)) (c : RAMCfg numRegs) :
    execs (a ++ b) c = execs b (execs a c) := by
  induction a generalizing c with
  | nil => rfl
  | cons i is ih => exact ih (exec i c)

private theorem safeAll_append_eq {w : Nat} (a b : List (RAMInstr numRegs)) (c : RAMCfg numRegs) :
    SafeAll w (a ++ b) c ↔ SafeAll w a c ∧ SafeAll w b (execs a c) := by
  induction a generalizing c with
  | nil => simp [SafeAll, execs]
  | cons i is ih =>
    simp only [List.cons_append, SafeAll, execs_cons]
    rw [ih (exec i c), and_assoc]

private theorem symExecTree_sound {w hp n : Nat} {rBase : Fin numRegs → Nat} {mBase : Nat → Nat} :
    ∀ (tr : CodeTree) {st st' : SymState} {c : RAMCfg numRegs},
      Fits w (hp + 9 * n + 3200) →
      SymMatch hp n rBase mBase st c →
      symExecTree tr st = some st' →
      SafeAll w tr.toList c ∧ SymMatch hp n rBase mBase st' (execs tr.toList c)
  | .leaf code, _, _, _, hfit, hm, hs => symExec_sound code hfit hm hs
  | .node l r, st, _, c, hfit, hm, hs => by
    simp only [symExecTree] at hs
    cases hl : symExecTree l st with
    | none => rw [hl] at hs; simp at hs
    | some st1 =>
      rw [hl] at hs
      obtain ⟨hSL, hmL⟩ := symExecTree_sound l hfit hm hl
      obtain ⟨hSR, hmR⟩ := symExecTree_sound r hfit hmL hs
      simp only [CodeTree.toList]
      rw [safeAll_append_eq, execs_append_eq]
      exact ⟨⟨hSL, hSR⟩, hmR⟩

@[expose] def symInit : SymState where
  regs := { r0 := some (.hpOff 0), r11 := some (.auxOff 0), r12 := some (.const 1) }
  hpMem := .empty
  auxMem := .empty

@[expose] def symPatchTree : CodeTree :=
  .node
    (.node
      (.node (.node (.leaf proPatch1) (.leaf proPatch2))
             (.node (.leaf proPatch3) (.leaf proPatch4)))
      (.node (.node (.leaf proPatch5) (.leaf proPatch6))
             (.node (.leaf proPatch7) (.leaf proPatch8))))
    (.node
      (.node (.node (.leaf proPatch9) (.leaf proPatch10))
             (.node (.leaf proPatch11) (.leaf proPatch12)))
      (.node (.node (.leaf proPatch13) (.leaf proPatch14))
             (.node (.leaf proPatch15) (.leaf proPatch16))))

@[expose] def symPatchCode : List (RAMInstr numRegs) := proPatchAll ++ proPatchRest

@[simp] private theorem symPatchCode_length : symPatchCode.length = 380 := by
  simp [symPatchCode]

private theorem symPatchTree_toList : symPatchTree.toList = symPatchCode := by
  simp [symPatchTree, symPatchCode, proPatchAll, proPatchRest, CodeTree.toList, List.append_assoc]

@[expose] def symFinalOpt : Option SymState := symExecTree symPatchTree symInit

theorem symFinal_isSome : symFinalOpt.isSome = true := by decide

@[expose] def symFinal : SymState := symFinalOpt.get symFinal_isSome

private theorem symExecTree_patch_eq : symExecTree symPatchTree symInit = some symFinal := by
  unfold symFinal
  exact Option.some_get symFinal_isSome |>.symm

@[expose] def finalHpSym (off : Nat) : SymVal :=
  (Trie.get 9 symFinal.hpMem off).getD (.const 0)

@[expose] def finalAuxSym (off : Nat) : SymVal :=
  (Trie.get 12 symFinal.auxMem off).getD (.const (afterRow3Aux off))

@[expose] def allTree : Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, f => f lo
  | d + 1, lo, f => allTree d lo f && allTree d (lo + 2 ^ d) f

private theorem allTree_iff : ∀ (d lo : Nat) (f : Nat → Bool),
    allTree d lo f = true ↔ ∀ k, lo ≤ k → k < lo + 2 ^ d → f k = true
  | 0, lo, f => by
    simp only [allTree, Nat.pow_zero]
    constructor
    · intro h k h1 h2
      have hkeq : k = lo := by omega
      rw [hkeq]; exact h
    · intro h; exact h lo le_rfl (by omega)
  | d + 1, lo, f => by
    simp only [allTree, Bool.and_eq_true, allTree_iff d]
    constructor
    · rintro ⟨h1, h2⟩ k hk1 hk2
      by_cases hmid : k < lo + 2 ^ d
      · exact h1 k hk1 hmid
      · exact h2 k (by omega) (by rw [Nat.pow_succ] at hk2; omega)
    · intro h
      exact ⟨fun k hk1 hk2 => h k hk1 (by rw [Nat.pow_succ]; omega),
        fun k hk1 hk2 => h k (by omega) (by rw [Nat.pow_succ]; omega)⟩

/-- Bool-conditional `symKeyTableCell` using `Nat.ble` / `Nat.beq` for `O(1)` `whnf` evaluation. -/
@[expose] def symKeyTableCell (r key : Nat) : SymVal :=
  if Nat.ble (key + 1) 8 then .const 0
  else
    let tag := key >>> 3
    let wt := key &&& 7
    let unk := SymVal.const (unkWtEntry wt)
    let reqVar (v : Nat) := if Nat.beq wt 0 then SymVal.const v else .const 0
    let reqLenC (v : Nat) := if Nat.beq wt 2 then SymVal.const v else .const 0
    let reqLenA (row : Nat) := if Nat.beq wt 2 then SymVal.auxOff (128 * row) else .const 0
    if Nat.beq r 0 then
      if Nat.beq tag 1 then reqLenA 1
      else if Nat.beq tag 2 then reqLenA 2
      else if Nat.beq tag 3 then reqLenA 3
      else unk
    else if Nat.beq r 1 then
      if Nat.beq tag 1 then reqLenC 252
      else if Nat.beq tag 2 then reqVar 114
      else if Nat.beq tag 3 then reqVar 115
      else if Nat.beq tag 4 then reqLenA 4
      else unk
    else if Nat.beq r 2 then
      if Nat.beq tag 1 then reqVar 121
      else if Nat.beq tag 2 then reqVar 105
      else if Nat.beq tag 3 then reqLenA 6
      else if Nat.beq tag 4 then reqLenC 263
      else if Nat.beq tag 5 then reqVar 106
      else if Nat.beq tag 6 then reqLenC 233
      else unk
    else if Nat.beq r 3 then
      if Nat.ble tag 11 then reqLenC (220 + tag) else unk
    else if Nat.beq r 4 then
      if Nat.beq tag 1 then reqVar 117 else if Nat.beq tag 2 then reqVar 118 else unk
    else if Nat.beq r 5 then
      if Nat.beq tag 1 then reqVar 127 else if Nat.beq tag 2 then reqVar 128 else unk
    else if Nat.beq r 6 then
      if Nat.beq tag 1 then reqLenA 12
      else if Nat.beq tag 2 then reqLenA 13
      else unk
    else if Nat.beq r 7 then
      if Nat.beq tag 1 then reqLenC 232 else unk
    else if Nat.beq r 8 then
      if Nat.beq tag 1 then reqLenC 232
      else if Nat.beq tag 2 then reqLenA 18
      else unk
    else if Nat.beq r 9 then
      if Nat.beq tag 1 then reqLenC 232
      else if Nat.beq tag 2 then reqLenA 19
      else unk
    else if Nat.beq r 10 then
      if Nat.beq tag 1 then reqLenC 232
      else if Nat.beq tag 3 then reqLenA 19
      else unk
    else if Nat.beq r 11 then
      if Nat.beq tag 1 then reqLenC 232
      else if Nat.beq tag 2 then reqLenA 18
      else if Nat.beq tag 3 then reqLenA 19
      else unk
    else if Nat.beq r 12 then
      if Nat.beq tag 1 then reqVar 212
      else if Nat.beq tag 2 then reqLenC 352
      else if Nat.beq tag 3 then reqLenC 354
      else unk
    else if Nat.beq r 13 then
      if Nat.beq tag 1 then reqVar 218
      else if Nat.beq tag 2 then reqLenC 358
      else if Nat.beq tag 3 then reqLenC 360
      else unk
    else if Nat.beq r 14 then
      if Nat.beq tag 1 then reqVar 107
      else if Nat.beq tag 2 then reqLenA 20
      else unk
    else if Nat.beq r 15 then
      if Nat.beq tag 1 then reqVar 107
      else if Nat.beq tag 2 then reqLenA 20
      else if Nat.beq tag 3 then reqLenC 339
      else unk
    else if Nat.beq r 16 then
      if Nat.beq tag 1 then reqVar 107
      else if Nat.beq tag 2 then reqLenA 20
      else if Nat.beq tag 3 then reqLenC 339
      else if Nat.beq tag 4 then reqLenC 341
      else unk
    else if Nat.beq r 17 then
      if Nat.beq tag 1 then reqVar 107
      else if Nat.beq tag 2 then reqLenA 20
      else if Nat.beq tag 3 then reqLenC 339
      else if Nat.beq tag 4 then reqLenC 341
      else if Nat.beq tag 5 then reqLenC 343
      else unk
    else if Nat.beq r 18 then
      if Nat.beq tag 1 then reqVar 206
      else if Nat.beq tag 2 then reqLenC 97
      else if Nat.beq tag 3 then reqLenC 98
      else unk
    else if Nat.beq r 19 then
      if Nat.beq tag 1 then reqVar 210
      else if Nat.beq tag 2 then reqVar 211
      else if Nat.beq tag 3 then reqLenC 102
      else if Nat.beq tag 4 then reqVar 104
      else unk
    else
      if Nat.beq tag 1 then reqLenC 335
      else if Nat.beq tag 2 then reqLenC 337
      else unk

@[expose] def fastBaseCell (r key : Nat) : Nat :=
  if Nat.ble (key + 1) 8 then 0
  else if (rowMask r).testBit (key / 8 - 1) then 0
  else
    let wt := key % 8
    if Nat.beq wt 0 then 103
    else if Nat.beq wt 1 then 3
    else if Nat.beq wt 2 then 361
    else if Nat.beq wt 3 then 1
    else if Nat.beq wt 5 then 2
    else 0

@[expose] def fastAfterRow3Aux (off : Nat) : Nat :=
  if Nat.ble 394 off && Nat.ble off 474 && Nat.beq ((off - 394) % 8) 0 then
    221 + (off - 394) / 8
  else fastBaseCell (off / 128) (off % 128)

private theorem fastBaseCell_eq (r key : Nat) : fastBaseCell r key = baseCell r key := by
  unfold fastBaseCell baseCell unkWtEntry
  dsimp only
  simp only [Nat.ble_eq, Nat.beq_eq]
  split_ifs <;> first | rfl | omega

private theorem fastAfterRow3Aux_eq (off : Nat) : fastAfterRow3Aux off = afterRow3Aux off := by
  unfold fastAfterRow3Aux afterRow3Aux
  rw [fastBaseCell_eq]
  by_cases hc : 394 ≤ off ∧ off ≤ 474 ∧ (off - 394) % 8 = 0
  · have hb : (Nat.ble 394 off && Nat.ble off 474 && Nat.beq ((off - 394) % 8) 0) = true := by
      simp [Nat.ble_eq, hc.1, hc.2.1, hc.2.2]
    simp only [hb, ↓reduceIte]; rw [ite_eq_left hc]
  · have hb : (Nat.ble 394 off && Nat.ble off 474 && Nat.beq ((off - 394) % 8) 0) = false := by
      rw [Bool.eq_false_iff]
      intro ht
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at ht
      exact hc ⟨ht.1.1, ht.1.2, ht.2⟩
    simp only [hb, Bool.false_eq_true, ↓reduceIte]; rw [ite_eq_right hc]

@[expose] def fastFinalAuxSym (off : Nat) : SymVal :=
  (Trie.get 12 symFinal.auxMem off).getD (.const (fastAfterRow3Aux off))

private theorem fastFinalAuxSym_eq (off : Nat) : fastFinalAuxSym off = finalAuxSym off := by
  unfold fastFinalAuxSym finalAuxSym
  rw [fastAfterRow3Aux_eq]

private theorem symKeyTableCell_eval (hp aux r key : Nat) :
    (symKeyTableCell r key).eval hp aux = keyTableCell aux r key := by
  unfold symKeyTableCell keyTableCell
  dsimp only
  by_cases hk8 : key < 8
  · have hkB : Nat.ble (key + 1) 8 = true := Nat.ble_eq.mpr hk8
    simp [hk8, hkB, SymVal.eval]
  · have hkB : Nat.ble (key + 1) 8 = false := Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp hk8)
    simp only [hkB, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right hk8]
    by_cases hr20 : r < 20
    · interval_cases r <;>
        simp +decide only [Nat.ble_eq, Nat.beq_eq, ↓reduceIte] <;>
        (repeat split_ifs) <;> simp only [SymVal.eval]
    · have hne : ∀ k, k < 20 → (r = k ↔ False) := fun _ hk => iff_false_intro (by omega)
      simp only [Nat.beq_eq, hne 0 (by decide), hne 1 (by decide), hne 2 (by decide),
        hne 3 (by decide), hne 4 (by decide), hne 5 (by decide), hne 6 (by decide),
        hne 7 (by decide), hne 8 (by decide), hne 9 (by decide), hne 10 (by decide),
        hne 11 (by decide), hne 12 (by decide), hne 13 (by decide), hne 14 (by decide),
        hne 15 (by decide), hne 16 (by decide), hne 17 (by decide), hne 18 (by decide),
        hne 19 (by decide), ↓reduceIte]
      (repeat split_ifs) <;> rfl

@[expose] def fastUnkWt (wt : Nat) : Nat :=
  if Nat.beq wt 0 then 103
  else if Nat.beq wt 1 then 3
  else if Nat.beq wt 2 then 361
  else if Nat.beq wt 3 then 1
  else if Nat.beq wt 5 then 2
  else 0

private theorem fastUnkWt_eq (wt : Nat) : fastUnkWt wt = unkWtEntry wt := by
  unfold fastUnkWt unkWtEntry
  simp only [Nat.beq_eq]

@[expose] def fastRowMeta (r : Nat) : Nat :=
  if Nat.beq r 18 then 1
  else if Nat.beq r 19 then 2
  else if Nat.beq r 20 then 3
  else if Nat.beq r 6 then 4
  else if Nat.ble 1 r && Nat.ble r 5 then 8
  else if Nat.beq r 12 then 20
  else if Nat.beq r 13 then 26
  else 0

private theorem fastRowMeta_eq (r : Nat) : fastRowMeta r = rowMeta126 r := by
  by_cases hr21 : r < 21
  · interval_cases r <;> decide
  · unfold fastRowMeta rowMeta126
    have hb : (Nat.ble 1 r && Nat.ble r 5) = false := by
      rw [Bool.eq_false_iff]; intro h; simp [Nat.ble_eq] at h; omega
    rw [hb]
    simp only [Nat.beq_eq, Bool.false_eq_true, ite_false]
    repeat rw [ite_eq_right (by omega)]

@[expose] def fastRowFlag (r : Nat) : Nat :=
  if Nat.beq r 1 then 1
  else if Nat.beq r 2 then 10
  else if Nat.beq r 3 then 80
  else if Nat.beq r 4 then 6
  else 16

private theorem fastRowFlag_eq (r : Nat) : fastRowFlag r = rowFlagSlot r := by
  unfold fastRowFlag rowFlagSlot
  simp only [Nat.beq_eq]

@[expose] def fastRowOf7 (vt : Nat) : Nat :=
  [7, 7, 8, 11, 8, 10, 9, 9, 11, 8, 9, 8].getD vt 7

private theorem fastRowOf7_eq {vt : Nat} (h1 : 1 ≤ vt) (h11 : vt ≤ 11) :
    fastRowOf7 vt = rowOf 7 vt := by
  interval_cases vt <;> decide

@[expose] def fastRowOf10 (vt : Nat) : Nat :=
  [14, 14, 16, 15, 16, 16, 14, 15, 17, 17, 17, 14].getD vt 14

private theorem fastRowOf10_eq {vt : Nat} (h11 : vt ≤ 11) :
    fastRowOf10 vt = rowOf 10 vt := by
  interval_cases vt <;> decide

private theorem chk_unk_cells :
    allTree 3 0 (fun wt =>
      SymVal.beq (fastFinalAuxSym (912 + wt)) (.const (fastUnkWt wt))) = true := by
  decide

private theorem chk_key_cells :
    allTree 5 0 (fun r =>
      if Nat.ble r 20 then
        allTree 7 0 (fun key =>
          if Nat.ble (key + 1) 126 then
            SymVal.beq (fastFinalAuxSym (128 * r + key)) (symKeyTableCell r key)
          else true)
      else true) = true := by
  decide

private theorem chk_meta_cells :
    allTree 5 0 (fun r =>
      if Nat.ble r 20 then
        SymVal.beq (fastFinalAuxSym (128 * r + 126)) (.const (fastRowMeta r))
      else true) = true := by
  decide

private theorem chk_flag_cells :
    allTree 3 0 (fun r =>
      if Nat.ble 1 r && Nat.ble r 5 then
        SymVal.beq (fastFinalAuxSym (128 * r + 127)) (.hpOff (fastRowFlag r))
      else true) = true := by
  decide

private theorem chk_chk_ptrs :
    allTree 4 0 (fun vt =>
      if Nat.ble 1 vt && Nat.ble vt 11 then
        SymVal.beq (finalHpSym (118 + vt)) (.auxOff (128 * fastRowOf7 vt))
      else true) = true := by
  decide

private theorem chk_uc_ptrs :
    allTree 4 0 (fun vt =>
      if Nat.ble vt 11 then
        SymVal.beq (fastFinalAuxSym (2688 + vt)) (.auxOff (128 * fastRowOf10 vt))
      else true) = true := by
  decide

private theorem chk_uc_some :
    allTree 4 0 (fun vt =>
      if Nat.ble vt 11 then (Trie.get 12 symFinal.auxMem (2688 + vt)).isSome
      else true) = true := by
  decide

private theorem symFinal_regHp : symFinal.regs.r0 = some (.hpOff 0) := by decide
private theorem symFinal_rAcc  : symFinal.regs.r11 = some (.auxOff 0) := by decide
private theorem symFinal_rMask : symFinal.regs.r3 = none := by decide

end SymEval

/-! ## 3. Step-by-step `DetB` proofs of `proSetup`, `symPatchCode`, `proFin`, and `spqrPrologue` -/

section PrologueProof

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private structure ScratchAfterMeta (hp fp x n : Nat) (m0 mem : Nat → Nat) : Prop where
  mem_low  : ∀ a, a < hp → mem a = m0 a
  mem_gen  : mem hp = 1
  mem_z1   : ∀ k, 1 ≤ k → k ≤ 113 → mem (hp + k) = 0
  mem_114  : mem (hp + 114) = n
  mem_115  : mem (hp + 115) = fp
  mem_116  : mem (hp + 116) = hp
  mem_117  : mem (hp + 117) = x + 1
  mem_118  : mem (hp + 118) = hp + 400 + 3 * n
  mem_z2   : ∀ k, 119 ≤ k → k ≤ 152 → mem (hp + k) = 0
  mem_254  : mem (hp + 254) = (hp + 400 + 3 * n) + 912
  mem_255  : mem (hp + 255) = (hp + 400 + 3 * n) + 2688

private theorem ScratchAfterMeta_upd_hi {hp fp x n a v : Nat} {m0 mem : Nat → Nat}
    (hs : ScratchAfterMeta hp fp x n m0 mem)
    (ha : (hp + 152 < a ∧ a < hp + 254) ∨ hp + 255 < a) :
    ScratchAfterMeta hp fp x n m0 (Function.update mem a v) := by
  refine ⟨fun b hb => ?_, ?_, fun k h1 h2 => ?_, ?_, ?_, ?_, ?_, ?_, fun k h1 h2 => ?_, ?_, ?_⟩
  all_goals rw [Function.update_of_ne (by omega)]
  exacts [hs.mem_low _ hb, hs.mem_gen, hs.mem_z1 _ h1 h2, hs.mem_114, hs.mem_115, hs.mem_116,
    hs.mem_117, hs.mem_118, hs.mem_z2 _ h1 h2, hs.mem_254, hs.mem_255]

private def InvZ (w fp hp x n q0 : Nat) (m0 : Nat → Nat) (rem : Nat)
    (c : RAMCfg numRegs) : Prop :=
  rem ≤ 19 ∧ c.queries = q0 ∧ c.data.regs regHp = hp ∧ c.data.regs rW = w ∧
  c.data.regs rMask = 2 ^ w - 1 ∧ c.data.regs rDepth = n ∧ c.data.regs rEnd = fp ∧
  c.data.regs rPos = x + 1 ∧ c.data.regs rShift = 1 ∧ c.data.regs rBuf = 0 ∧
  c.data.regs rRem = rem ∧ c.data.regs t1 = hp + 1 + 8 * (19 - rem) ∧
  c.data.mem hp = 1 ∧ (∀ k, 1 ≤ k → k ≤ 8 * (19 - rem) → c.data.mem (hp + k) = 0) ∧
  (∀ a, a < hp → c.data.mem a = m0 a)

private theorem proHdr_det (dst o : Nat) (hb : BlockAt p o (proHdr w dst))
    {hb0 fp hp x q0 : Nat} {m0 : Nat → Nat} {bs : Bytes}
    (hw : 64 ≤ w) (hfp : fp + dst + 1 < hp)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200)) :
    DetB (spec := spec) w M p o 23
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem (fp + dst + 1) = x ∧ ∀ a, a < hp → c.data.mem a = m0 a)
      (execs (proHdr w dst)) (fun _ c1 => InvZ w fp hp x bs.length q0 m0 19 c1) 23 := by
  have hw1 : 1 ≤ w := by omega
  obtain ⟨hmx_len, _, hxh⟩ := blob_facts (by omega) hBlob
  have hx_lt_hp : x < hp := by generalize (9 * bs.length) / w = qd at hxh; omega
  have hsh_lt : 1 <<< (w - 1) < 2 ^ w := shift_one_lt (by omega)
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (proHdr w dst) o hb).mono'
    (fun c ⟨_, hF, hH, hm_arg, hlow⟩ => by
      have hmx : c.data.mem x = 9 * bs.length + 1 := by rw [hlow x hx_lt_hp, hmx_len]
      det_simp [proHdr, hF, hH, hm_arg, hmx]
      and_intros
      all_goals (first
        | exact shift_mask_full_lt hw1
        | exact lt_of_le_of_lt (Nat.sub_le _ 1) hsh_lt
        | exact hsh_lt
        | exact lt_of_le_of_lt (Nat.sub_le w 1) Nat.lt_two_pow_self
        | fits_close))
    (fun c _ ⟨hq, hF, hH, hm_arg, hlow⟩ _ => by
      have hmx : c.data.mem x = 9 * bs.length + 1 := by rw [hlow x hx_lt_hp, hmx_len]
      have hdiv9 : (9 * bs.length + 1 - 1) / 9 = bs.length := by omega
      det_simp [InvZ, proHdr, hq, hF, hH, hm_arg, hmx, hdiv9, shift_mask_full hw1,
        Nat.sub_self, Nat.mul_zero, Nat.add_zero, le_rfl]
      exact ⟨fun _ _ _ => by omega, fun a ha => by rw [ite_eq_right (by omega)]; exact hlow a ha⟩) le_rfl

private theorem proZLoop_det (o : Nat) (hb : BlockAt p o (proZLoop o))
    (fp hp x n q0 : Nat) (m0 : Nat → Nat)
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * n + 3200)) :
    ∃ g, DetB (spec := spec) w M p o 19
      (InvZ w fp hp x n q0 m0 19) g (fun _ c' => InvZ w fp hp x n q0 m0 0 c') 362 := by
  have hbBody : BlockAt p (o + 1) proZ9 :=
    (show BlockAt p o ([RAMInstr.branch (.eq rRem rBuf) (o + 19)] ++ (proZ9 ++ [RAMInstr.jump o])) from hb).right.left
  obtain ⟨gL, hgL⟩ := det_loopBlock (spec := spec) (w := w) (M := M) (p := p)
    (fun _ => 17) (.eq rRem rBuf) proZ9 (InvZ w fp hp x n q0 m0) hb (fun _ _ _ h => h)
    (fun _ _ h0 => by simp [condHolds, h0.2.2.2.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2.2.1])
    (fun _ _ _ hk => by simp [condHolds, hk.2.2.2.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.1])
    (fun k => ⟨execs proZ9,
      (det_straight (spec := spec) (w := w) (M := M) (p := p) proZ9 (o + 1) hbBody).mono'
        (fun c ⟨hle, _, _, _, _, _, _, _, hS, _, hR, ht1, _, _, _⟩ => by
          det_simp [proZ9, hS, hR, ht1]; and_intros <;> fits_close)
        (fun c _ ⟨hle, hq, hH, hW, hM, hD, hE, hP, hS, hB, hR, ht1, hgen, hz, hlow⟩ _ => by
          det_simp [InvZ, proZ9, hq, hH, hW, hM, hD, hE, hP, hS, hB, hR, ht1]
          refine ⟨by omega, by omega, by omega,
            by (repeat rw [ite_eq_right (by omega)]); exact hgen,
            fun j hj1 hj2 => by
              by_cases hjold : j ≤ 8 * (19 - (k + 1))
              · (repeat rw [ite_eq_right (by omega)]); exact hz j hj1 hjold
              · split_ifs <;> first | rfl | omega,
            fun a ha => by (repeat rw [ite_eq_right (by omega)]); exact hlow a ha⟩) le_rfl⟩) 19
  exact ⟨gL, hgL.mono' (fun _ h => h) (fun _ _ _ h => h) (by decide)⟩

private def InvOuter (w fp hp x n q0 : Nat) (m0 : Nat → Nat) (rem : Nat)
    (c : RAMCfg numRegs) : Prop :=
  let aux := hp + 400 + 3 * n
  rem ≤ 21 ∧ c.queries = q0 ∧ c.data.regs regHp = hp ∧ c.data.regs rMask = 2 ^ w - 1 ∧
  c.data.regs rAcc = aux ∧ c.data.regs rShift = 1 ∧ c.data.regs rBuf = 0 ∧
  c.data.regs rPos = 103 ∧ c.data.regs rEnd = 3 ∧ c.data.regs rPtr = 361 ∧
  c.data.regs regFp = 2 ∧ c.data.regs rMode = hp + 200 + (21 - rem) ∧
  c.data.regs t1 = aux + 128 * (21 - rem) ∧ c.data.regs rRem = rem ∧
  ScratchAfterMeta hp fp x n m0 c.data.mem ∧
  (∀ r, r < 21 → c.data.mem (hp + 200 + r) = rowMask r) ∧
  (∀ r key, r < 21 - rem → key < 128 → c.data.mem (aux + 128 * r + key) = baseCell r key)

private theorem proMetaMask_det (o : Nat)
    (hb : BlockAt p o (proMeta ++ proMaskSetupA ++ proMaskSetupB ++ proMaskInit))
    (fp hp x n q0 : Nat) (m0 : Nat → Nat)
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * n + 3200)) :
    ∃ g, DetB (spec := spec) w M p o 87
      (InvZ w fp hp x n q0 m0 0) g (fun _ c' => InvOuter w fp hp x n q0 m0 21 c') 87 := by
  obtain ⟨hb123, hbInit⟩ := blk_split (oB := o + 79) hb
  obtain ⟨hb12, hbB⟩ := blk_split (oB := o + 51) hb123
  obtain ⟨hbMeta, hbA⟩ := blk_split (oB := o + 27) hb12
  let aux := hp + 400 + 3 * n
  let Mid1 (c : RAMCfg numRegs) : Prop :=
    c.queries = q0 ∧ c.data.regs regHp = hp ∧ c.data.regs rMask = 2 ^ w - 1 ∧
    c.data.regs rAcc = aux ∧ c.data.regs rShift = 1 ∧ c.data.regs rBuf = 0 ∧
    ScratchAfterMeta hp fp x n m0 c.data.mem
  have dMeta : DetB (spec := spec) w M p o 27 (InvZ w fp hp x n q0 m0 0) (execs proMeta)
      (fun _ c1 => Mid1 c1) 27 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) proMeta o hbMeta).mono'
      (fun c ⟨_, _, hH, _, _, hD, _, _, hS, _, _, _, _, _, _⟩ => by
        det_simp [proMeta, hH, hD, hS]
        and_intros <;> first | exact fits_64 hw (by omega) | exact fits_mono hfit (by omega))
      (fun c _ ⟨_, hq, hH, _, hM, hD, hE, hP, hS, hB, _, _, hgen, hz, hlow⟩ _ => by
        have haux_eq : hp + (n * 3 + 400) = aux := by dsimp [aux]; omega
        det_simp [Mid1, proMeta, hq, hH, hM, hD, hE, hP, hS, hB, haux_eq]
        refine ⟨fun a ha => ?_, ?_, fun k h1 h2 => ?_, ?_, ?_, ?_, ?_, ?_, fun k h1 h2 => ?_, ?_, ?_⟩
        all_goals simp only [Function.update_apply]
        all_goals repeat (first | rw [ite_eq_right (by omega)] | rw [ite_eq_left (by omega)])
        exacts [hlow a ha, hgen, hz k h1 (by omega), hz k (by omega) h2]) le_rfl
  let Mid2 (c : RAMCfg numRegs) : Prop :=
    Mid1 c ∧ c.data.regs t1 = hp + 207 ∧ c.data.regs rPos = 15 ∧
    c.data.regs rEnd = 7 ∧ c.data.regs rPtr = 3 ∧
    (∀ r, r < 8 → c.data.mem (hp + 200 + r) = rowMask r)
  have dA : DetB (spec := spec) w M p (o + 27) 24 Mid1 (execs proMaskSetupA) (fun _ c2 => Mid2 c2) 24 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) proMaskSetupA (o + 27) hbA).mono'
      (fun c ⟨_, hH, _, _, hS, _, _⟩ => by det_simp [proMaskSetupA, hH, hS]; and_intros <;> fits_close)
      (fun c _ ⟨hq, hH, hM, hA, hS, hB, hscr⟩ _ => by
        have hk := execs_avoidRegs [regHp, rMask, rAcc, rShift, rBuf] proMaskSetupA c (by rfl)
        have hscr' : ScratchAfterMeta hp fp x n m0 (execs proMaskSetupA c).data.mem := by
          det_simp [proMaskSetupA, hH, hS]; repeat apply ScratchAfterMeta_upd_hi _ (Or.inl ⟨by omega, by omega⟩)
          exact hscr
        refine ⟨⟨by simp [execs_queries, hq], (hk regHp (by decide)).trans hH,
          (hk rMask (by decide)).trans hM, (hk rAcc (by decide)).trans hA,
          (hk rShift (by decide)).trans hS, (hk rBuf (by decide)).trans hB, hscr'⟩,
          by det_simp [proMaskSetupA, hH, hS, Nat.add_assoc],
          by det_simp [proMaskSetupA], by det_simp [proMaskSetupA], by det_simp [proMaskSetupA],
          fun r hr => by
            interval_cases r <;> det_simp [proMaskSetupA, rowMask, List.getD, Nat.add_assoc,
              Nat.add_left_cancel_iff, hH, hS]⟩) le_rfl
  let Mid3 (c : RAMCfg numRegs) : Prop :=
    Mid1 c ∧ (∀ r, r < 21 → c.data.mem (hp + 200 + r) = rowMask r)
  have dB : DetB (spec := spec) w M p (o + 51) 28 Mid2 (execs proMaskSetupB) (fun _ c3 => Mid3 c3) 28 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) proMaskSetupB (o + 51) hbB).mono'
      (fun c ⟨⟨_, _, _, _, hS, _, _⟩, ht1, _⟩ => by
        det_simp [proMaskSetupB, hS, ht1]; and_intros <;> fits_close)
      (fun c _ ⟨⟨hq, hH, hM, hA, hS, hB, hscr⟩, ht1, hP, hE, hPtr, hm8⟩ _ => by
        have hk := execs_avoidRegs [regHp, rMask, rAcc, rShift, rBuf] proMaskSetupB c (by rfl)
        have hscr' : ScratchAfterMeta hp fp x n m0 (execs proMaskSetupB c).data.mem := by
          det_simp [proMaskSetupB, hS, ht1]; repeat apply ScratchAfterMeta_upd_hi _ (Or.inl ⟨by omega, by omega⟩)
          exact hscr
        refine ⟨⟨by simp [execs_queries, hq], (hk regHp (by decide)).trans hH,
          (hk rMask (by decide)).trans hM, (hk rAcc (by decide)).trans hA,
          (hk rShift (by decide)).trans hS, (hk rBuf (by decide)).trans hB, hscr'⟩, fun r hr => ?_⟩
        by_cases hr8 : r < 8
        · det_simp [proMaskSetupB, hS, ht1]; (repeat rw [ite_eq_right (by omega)]); exact hm8 r hr8
        · interval_cases r <;> det_simp [proMaskSetupB, rowMask, List.getD, Nat.add_assoc,
            Nat.add_left_cancel_iff, hS, ht1, hP, hE, hPtr]) le_rfl
  have dInit : DetB (spec := spec) w M p (o + 79) 8 Mid3 (execs proMaskInit)
      (fun _ c4 => InvOuter w fp hp x n q0 m0 21 c4) 8 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) proMaskInit (o + 79) hbInit).mono'
      (fun c ⟨⟨_, hH, _⟩, _⟩ => by det_simp [proMaskInit, hH]; and_intros <;> fits_close)
      (fun c _ ⟨⟨hq, hH, hM, hA, hS, hB, hscr⟩, hm21⟩ _ => by
        dsimp only [InvOuter, aux] at hA ⊢
        det_simp [proMaskInit, hq, hH, hM, hA, hS, hB, Nat.sub_self, Nat.mul_zero, Nat.add_zero, le_rfl]
        exact ⟨hscr, hm21, fun _ _ _ => by omega⟩) le_rfl
  exact seq_ex (l := 87) (t := 87)
    (seq_ex (l := 79) (t := 79) (seq_ex (l := 51) (t := 51) ⟨_, dMeta⟩ ⟨_, dA⟩) ⟨_, dB⟩) ⟨_, dInit⟩

private def InvInner (w fp hp x n q0 r outerRem : Nat) (m0 : Nat → Nat) (wrem : Nat)
    (c : RAMCfg numRegs) : Prop :=
  let aux := hp + 400 + 3 * n
  wrem ≤ 15 ∧ c.queries = q0 ∧ c.data.regs regHp = hp ∧ c.data.regs rMask = 2 ^ w - 1 ∧
  c.data.regs rAcc = aux ∧ c.data.regs rShift = 1 ∧ c.data.regs rBuf = 0 ∧
  c.data.regs rPos = 103 ∧ c.data.regs rEnd = 3 ∧ c.data.regs rPtr = 361 ∧
  c.data.regs regFp = 2 ∧ c.data.regs rMode = hp + 200 + r ∧ c.data.regs rRem = outerRem ∧
  c.data.regs t1 = aux + 128 * r + 8 + 8 * (15 - wrem) ∧
  c.data.regs t2 = (rowMask r) >>> (15 - wrem) ∧ c.data.regs rW = wrem ∧
  ScratchAfterMeta hp fp x n m0 c.data.mem ∧
  (∀ r', r' < 21 → c.data.mem (hp + 200 + r') = rowMask r') ∧
  (∀ r' key, r' < r → key < 128 → c.data.mem (aux + 128 * r' + key) = baseCell r' key) ∧
  (∀ key, key < 8 + 8 * (15 - wrem) → c.data.mem (aux + 128 * r + key) = baseCell r key)

private theorem proInner15_det (o : Nat) (hb : BlockAt p o (proInner15 o))
    (fp hp x n q0 r outerRem : Nat) (m0 : Nat → Nat)
    (hr : r < 21) (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * n + 3200)) :
    ∃ g, DetB (spec := spec) w M p o 39
      (InvInner w fp hp x n q0 r outerRem m0 15) g
      (fun _ c' => InvInner w fp hp x n q0 r outerRem m0 0 c') 346 := by
  have hbBody : BlockAt p (o + 1) (proInnerBody (o + 1)) :=
    (show BlockAt p o ([RAMInstr.branch (.eq rW rBuf) (o + 39)] ++
      (proInnerBody (o + 1) ++ [RAMInstr.jump o])) from hb).right.left
  obtain ⟨hbPreIte, hbPost⟩ := blk_split (oB := o + 36) hbBody
  obtain ⟨hbPre, hbIte⟩ := blk_split (oB := o + 2) hbPreIte
  obtain ⟨gL, hgL⟩ := det_loopBlock (spec := spec) (w := w) (M := M) (p := p)
    (fun _ => 21) (.eq rW rBuf) (proInnerBody (o + 1)) (InvInner w fp hp x n q0 r outerRem m0) hb
    (fun _ _ _ h => h)
    (fun _ _ h0 => by simp [condHolds, h0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.1])
    (fun _ _ _ hk => by simp [condHolds, hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.1])
    (fun k => by
      let MidPre (c1 : RAMCfg numRegs) : Prop :=
        InvInner w fp hp x n q0 r outerRem m0 (k + 1) c1 ∧
        c1.data.regs t3 = if (rowMask r).testBit (15 - (k + 1)) then 1 else 0
      have dPre : DetB (spec := spec) w M p (o + 1) 1
          (InvInner w fp hp x n q0 r outerRem m0 (k + 1)) (execs proInnerPre) (fun _ c1 => MidPre c1) 1 :=
        (det_straight (spec := spec) (w := w) (M := M) (p := p) proInnerPre (o + 1) hbPre).mono'
          (fun c hk => by
            det_simp [proInnerPre, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, shr_and_one]
            split_ifs <;> exact fits_64 hw (by decide))
          (fun c _ ⟨hle, hq, hH, hM, hA, hS, hB, hP, hE, hPtr, hF, hMd, hR, ht1, ht2, hW,
            hscr, hmsk, hprev, hcur⟩ _ => by
            have hk := execs_avoidRegs [regHp, rMask, rAcc, rShift, rBuf, rPos, rEnd, rPtr, regFp,
              rMode, rRem, t1, t2, rW] proInnerPre c (by rfl)
            have hm := execs_noStore proInnerPre c (by rfl)
            refine ⟨⟨hle, by simp [execs_queries, hq], (hk regHp (by decide)).trans hH,
              (hk rMask (by decide)).trans hM, (hk rAcc (by decide)).trans hA,
              (hk rShift (by decide)).trans hS, (hk rBuf (by decide)).trans hB,
              (hk rPos (by decide)).trans hP, (hk rEnd (by decide)).trans hE,
              (hk rPtr (by decide)).trans hPtr, (hk regFp (by decide)).trans hF,
              (hk rMode (by decide)).trans hMd, (hk rRem (by decide)).trans hR,
              (hk t1 (by decide)).trans ht1, (hk t2 (by decide)).trans ht2,
              (hk rW (by decide)).trans hW, hm ▸ hscr, hm ▸ hmsk, hm ▸ hprev, hm ▸ hcur⟩,
              by det_simp [proInnerPre, hS, ht2, shr_and_one]⟩) le_rfl
      let MidIte (c2 : RAMCfg numRegs) : Prop :=
        k + 1 ≤ 15 ∧ c2.queries = q0 ∧ c2.data.regs regHp = hp ∧ c2.data.regs rMask = 2 ^ w - 1 ∧
        c2.data.regs rAcc = hp + 400 + 3 * n ∧ c2.data.regs rShift = 1 ∧ c2.data.regs rBuf = 0 ∧
        c2.data.regs rPos = 103 ∧ c2.data.regs rEnd = 3 ∧ c2.data.regs rPtr = 361 ∧
        c2.data.regs regFp = 2 ∧ c2.data.regs rMode = hp + 200 + r ∧ c2.data.regs rRem = outerRem ∧
        c2.data.regs t1 = (hp + 400 + 3 * n) + 128 * r + 8 + 8 * (15 - k) ∧
        c2.data.regs t2 = (rowMask r) >>> (15 - (k + 1)) ∧ c2.data.regs rW = k + 1 ∧
        ScratchAfterMeta hp fp x n m0 c2.data.mem ∧
        (∀ r', r' < 21 → c2.data.mem (hp + 200 + r') = rowMask r') ∧
        (∀ r' key, r' < r → key < 128 → c2.data.mem ((hp + 400 + 3 * n) + 128 * r' + key) = baseCell r' key) ∧
        (∀ key, key < 8 + 8 * (15 - k) → c2.data.mem ((hp + 400 + 3 * n) + 128 * r + key) = baseCell r key)
      have mkArm : ∀ (code : List (RAMInstr numRegs)) (oA : Nat),
          BlockAt p oA code → code.length = 16 →
          AvoidRegs [regHp, rMask, rAcc, rShift, rBuf, rPos, rEnd, rPtr, regFp, rMode, rRem, t2, rW] code = true →
          (∀ c1, InvInner w fp hp x n q0 r outerRem m0 (k + 1) c1 → SafeAll w code c1) →
          (∀ c1, InvInner w fp hp x n q0 r outerRem m0 (k + 1) c1 →
            (execs code c1).data.regs t1 = (hp + 400 + 3 * n) + 128 * r + 8 + 8 * (15 - k) ∧
            ScratchAfterMeta hp fp x n m0 (execs code c1).data.mem ∧
            (∀ r', r' < 21 → (execs code c1).data.mem (hp + 200 + r') = rowMask r') ∧
            (∀ r' key, r' < r → key < 128 → (execs code c1).data.mem ((hp + 400 + 3 * n) + 128 * r' + key) = baseCell r' key) ∧
            (∀ key, key < 8 + 8 * (15 - k) → (execs code c1).data.mem ((hp + 400 + 3 * n) + 128 * r + key) = baseCell r key)) →
          DetB (spec := spec) w M p oA 16
            (InvInner w fp hp x n q0 r outerRem m0 (k + 1)) (execs code) (fun _ c2 => MidIte c2) 16 := by
        intro code oA hbA hlen hAv hSafe hEff
        have d0 := det_straight (spec := spec) (w := w) (M := M) (p := p) code oA hbA
        rw [hlen] at d0
        refine d0.mono' hSafe (fun c1 _ hk _ => ?_) le_rfl
        have hkr := execs_avoidRegs [regHp, rMask, rAcc, rShift, rBuf, rPos, rEnd, rPtr, regFp,
          rMode, rRem, t2, rW] code c1 hAv
        obtain ⟨ht1', hscr', hmsk', hprev', hcur'⟩ := hEff c1 hk
        obtain ⟨hle, hq, hH, hM, hA, hS, hB, hP, hE, hPtr, hF, hMd, hR, _, ht2, hW, _⟩ := hk
        exact ⟨hle, (execs_queries code c1).trans hq, (hkr regHp (by decide)).trans hH,
          (hkr rMask (by decide)).trans hM, (hkr rAcc (by decide)).trans hA,
          (hkr rShift (by decide)).trans hS, (hkr rBuf (by decide)).trans hB,
          (hkr rPos (by decide)).trans hP, (hkr rEnd (by decide)).trans hE,
          (hkr rPtr (by decide)).trans hPtr, (hkr regFp (by decide)).trans hF,
          (hkr rMode (by decide)).trans hMd, (hkr rRem (by decide)).trans hR,
          ht1', (hkr t2 (by decide)).trans ht2, (hkr rW (by decide)).trans hW,
          hscr', hmsk', hprev', hcur'⟩
      have hIte : ∃ gI, DetB (spec := spec) w M p (o + 2) 34 MidPre gI (fun _ c2 => MidIte c2) 18 := by
        have hbIte' : BlockAt p (o + 2) ([RAMInstr.branch (.eq t3 rBuf) (o + 20)] ++
            (proZ8 ++ ([RAMInstr.jump (o + 36)] ++ proWriteUnk))) := hbIte
        by_cases hbit : (rowMask r).testBit (15 - (k + 1)) = true
        · have dZ8 := mkArm proZ8 (o + 3) hbIte'.right.left rfl (by rfl)
            (fun c1 hk => by
              have hle := hk.1
              det_simp [proZ8, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
              and_intros <;> fits_close)
            (fun c1 ⟨hle, _, _, _, _, hS, hB, _, _, _, _, _, _, ht1, _, _, hscr, hmsk, hprev, hcur⟩ => by
              refine ⟨by det_simp [proZ8, hS, ht1]; omega,
                by det_simp [proZ8, hS, ht1]; (repeat apply ScratchAfterMeta_upd_hi _ (Or.inr (by omega))); exact hscr,
                fun r' hr' => by det_simp [proZ8, hS, ht1]; (repeat rw [ite_eq_right (by omega)]); exact hmsk r' hr',
                fun r' key hr' hkey => by det_simp [proZ8, hS, ht1]; (repeat rw [ite_eq_right (by omega)]); exact hprev r' key hr' hkey,
                fun key hkey => by
                  by_cases hold : key < 8 + 8 * (15 - (k + 1))
                  · det_simp [proZ8, hS, ht1]; (repeat rw [ite_eq_right (by omega)]); exact hcur key hold
                  · have hbc : baseCell r key = 0 := by
                      unfold baseCell; rw [ite_eq_right (by omega), show key / 8 - 1 = 15 - (k + 1) by omega]
                      simp only [hbit, ↓reduceIte]
                    rw [hbc]; det_simp [proZ8, hS, hB, ht1]; split_ifs <;> first | rfl | omega⟩)
          exact ite_false_detP (.eq t3 rBuf) proZ8 proWriteUnk (o + 2) hbIte MidPre
            (fun _ _ h => h) dZ8
            (fun _ _ ⟨hk, ht3⟩ => by simp only [condHolds, ht3, hbit, hk.2.2.2.2.2.2.1, ↓reduceIte]; decide)
            (fun _ _ ⟨hk, _⟩ => hk) (hle := rfl)
        · have hbf : (rowMask r).testBit (15 - (k + 1)) = false := Bool.eq_false_iff.mpr hbit
          have dUnk := mkArm proWriteUnk (o + 20) hbIte'.right.right.right rfl (by rfl)
            (fun c1 hk => by
              have hle := hk.1
              det_simp [proWriteUnk, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
              and_intros <;> fits_close)
            (fun c1 ⟨hle, _, _, _, _, hS, hB, hP, hE, hPtr, hF, _, _, ht1, _, _, hscr, hmsk, hprev, hcur⟩ => by
              refine ⟨by det_simp [proWriteUnk, hS, ht1]; omega,
                by det_simp [proWriteUnk, hS, ht1]; (repeat apply ScratchAfterMeta_upd_hi _ (Or.inr (by omega))); exact hscr,
                fun r' hr' => by det_simp [proWriteUnk, hS, ht1]; (repeat rw [ite_eq_right (by omega)]); exact hmsk r' hr',
                fun r' key hr' hkey => by det_simp [proWriteUnk, hS, ht1]; (repeat rw [ite_eq_right (by omega)]); exact hprev r' key hr' hkey,
                fun key hkey => by
                  by_cases hold : key < 8 + 8 * (15 - (k + 1))
                  · det_simp [proWriteUnk, hS, ht1]; (repeat rw [ite_eq_right (by omega)]); exact hcur key hold
                  · have hbc : baseCell r key = unkWtEntry (key % 8) := by
                      unfold baseCell; rw [ite_eq_right (by omega), show key / 8 - 1 = 15 - (k + 1) by omega]
                      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                    rw [hbc]; set wt := key - (8 + 8 * (15 - (k + 1)))
                    rw [show key % 8 = wt by omega, show key = 8 + 8 * (15 - (k + 1)) + wt by omega]
                    det_simp [proWriteUnk, hS, hB, hP, hE, hPtr, hF, ht1]
                    have hwt8 : wt < 8 := by omega
                    interval_cases wt <;> simp +decide only [unkWtEntry, ↓reduceIte] <;>
                      repeat (first | rw [ite_eq_right (by omega)] | rw [ite_eq_left (by omega)])⟩)
          obtain ⟨gT, hgT⟩ := ite_true_det1 (.eq t3 rBuf) proZ8 proWriteUnk (o + 2) hbIte MidPre dUnk
            (fun _ _ ⟨hk, ht3⟩ => by simp only [condHolds, ht3, hbf, Bool.false_eq_true, ↓reduceIte, hk.2.2.2.2.2.2.1]; decide)
            (fun _ _ ⟨hk, _⟩ => hk)
          exact ⟨gT, hgT.mono' (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩
      have dPost : DetB (spec := spec) w M p (o + 36) 2 MidIte (execs proInnerPost)
          (fun _ c3 => InvInner w fp hp x n q0 r outerRem m0 k c3) 2 :=
        (det_straight (spec := spec) (w := w) (M := M) (p := p) proInnerPost (o + 36) hbPost).mono'
          (fun c2 hk => by
            have hle := hk.1
            have hshr_lt : (rowMask r) >>> (15 - (k + 1)) >>> 1 < 2 ^ 64 :=
              lt_of_le_of_lt (le_trans (Nat.shiftRight_le _ _) (le_trans (Nat.shiftRight_le _ _) (rowMask_le r))) (by decide)
            det_simp [proInnerPost, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
            exact ⟨fits_64 hw hshr_lt, fits_64 hw (by omega)⟩)
          (fun c2 _ ⟨hle, hq, hH, hM, hA, hS, hB, hP, hE, hPtr, hF, hMd, hR, ht1, ht2, hW,
            hscr, hmsk, hprev, hcur⟩ _ => by
            have hkr := execs_avoidRegs [regHp, rMask, rAcc, rShift, rBuf, rPos, rEnd, rPtr, regFp,
              rMode, rRem, t1] proInnerPost c2 (by rfl)
            have hm := execs_noStore proInnerPost c2 (by rfl)
            have hj1 : (15 - (k + 1)) + 1 = 15 - k := by omega
            refine ⟨by omega, (execs_queries proInnerPost c2).trans hq, (hkr regHp (by decide)).trans hH,
              (hkr rMask (by decide)).trans hM, (hkr rAcc (by decide)).trans hA,
              (hkr rShift (by decide)).trans hS, (hkr rBuf (by decide)).trans hB,
              (hkr rPos (by decide)).trans hP, (hkr rEnd (by decide)).trans hE,
              (hkr rPtr (by decide)).trans hPtr, (hkr regFp (by decide)).trans hF,
              (hkr rMode (by decide)).trans hMd, (hkr rRem (by decide)).trans hR,
              (hkr t1 (by decide)).trans ht1, by det_simp [proInnerPost, hS, ht2, shr_succ, hj1],
              by det_simp [proInnerPost, hS, hW, Nat.add_sub_cancel],
              hm ▸ hscr, hm ▸ hmsk, hm ▸ hprev, hm ▸ hcur⟩) le_rfl
      exact seq_ex (l := 37) (t := 21) (seq_ex (l := 35) (t := 19) ⟨_, dPre⟩ hIte) ⟨_, dPost⟩) 15
  exact ⟨gL, hgL.mono' (fun _ h => h) (fun _ _ _ h => h) (by decide)⟩

private theorem execs_proZ8_mem (c : RAMCfg numRegs) (hS : c.data.regs rShift = 1) (a : Nat) :
    (execs proZ8 c).data.mem a =
      if c.data.regs t1 ≤ a ∧ a < c.data.regs t1 + 8 then c.data.regs rBuf else c.data.mem a := by
  simp +decide only [proZ8, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
    Function.update_apply, ite_true, ite_false, hS]
  split_ifs <;> first | rfl | omega

private theorem execs_proOuterMid_mem (c : RAMCfg numRegs) :
    (execs (proZ8 ++ proOuterMid) c).data.mem = (execs proZ8 c).data.mem := by
  rw [execs_append_eq]
  simp +decide only [proOuterMid, execs_cons, execs_nil, exec, set_mem]

private theorem proOuter21_det (o : Nat) (hb : BlockAt p o (proOuter21 o))
    (fp hp x n q0 : Nat) (m0 : Nat → Nat)
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * n + 3200)) :
    ∃ g, DetB (spec := spec) w M p o 61
      (InvOuter w fp hp x n q0 m0 21) g (fun _ c' => InvOuter w fp hp x n q0 m0 0 c') 7729 := by
  have hbBody : BlockAt p (o + 1) (proOuterBody (o + 1)) :=
    (show BlockAt p o ([RAMInstr.branch (.eq rRem rBuf) (o + 61)] ++
      (proOuterBody (o + 1) ++ [RAMInstr.jump o])) from hb).right.left
  obtain ⟨hb123, hbPost⟩ := blk_split (oB := o + 58) hbBody
  obtain ⟨hb12, hbIn⟩ := blk_split (oB := o + 19) hb123
  obtain ⟨gL, hgL⟩ := det_loopBlock (spec := spec) (w := w) (M := M) (p := p)
    (fun _ => 366) (.eq rRem rBuf) (proOuterBody (o + 1)) (InvOuter w fp hp x n q0 m0) hb
    (fun _ _ _ h => h)
    (fun _ _ h0 => by simp [condHolds, h0.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.1])
    (fun _ _ _ hk => by simp [condHolds, hk.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.1])
    (fun k => by
      by_cases hle21 : k + 1 ≤ 21
      · have hr21 : 21 - (k + 1) < 21 := by omega
        have dZMid : DetB (spec := spec) w M p (o + 1) 18
            (InvOuter w fp hp x n q0 m0 (k + 1)) (execs (proZ8 ++ proOuterMid))
            (fun _ c1 => InvInner w fp hp x n q0 (21 - (k + 1)) (k + 1) m0 15 c1) 18 :=
          (det_straight (spec := spec) (w := w) (M := M) (p := p) (proZ8 ++ proOuterMid) (o + 1) hb12).mono'
            (fun c hk => by
              det_simp [proZ8, proOuterMid, List.append_assoc, hk.2.2.2.2.2.1,
                hk.2.2.2.2.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.2.2.2.1]
              and_intros <;> fits_close)
            (fun c _ ⟨_, hq, hH, hM, hA, hS, hB, hP, hE, hPtr, hF, hMd, ht1, hR, hscr, hmsk, hprev⟩ _ => by
              have hkr := execs_avoidRegs [regHp, rMask, rAcc, rShift, rBuf, rPos, rEnd, rPtr,
                regFp, rMode, rRem] (proZ8 ++ proOuterMid) c (by rfl)
              have hscr' : ScratchAfterMeta hp fp x n m0 (execs (proZ8 ++ proOuterMid) c).data.mem := by
                det_simp [proZ8, proOuterMid, hS, ht1]
                (repeat apply ScratchAfterMeta_upd_hi _ (Or.inr (by omega))); exact hscr
              have hmr : (execs proZ8 c).data.mem (hp + 200 + (21 - (k + 1))) = rowMask (21 - (k + 1)) := by
                rw [execs_proZ8_mem c hS, ht1, ite_eq_right (by omega)]; exact hmsk _ hr21
              refine ⟨le_rfl, (execs_queries _ c).trans hq, (hkr regHp (by decide)).trans hH,
                (hkr rMask (by decide)).trans hM, (hkr rAcc (by decide)).trans hA,
                (hkr rShift (by decide)).trans hS, (hkr rBuf (by decide)).trans hB,
                (hkr rPos (by decide)).trans hP, (hkr rEnd (by decide)).trans hE,
                (hkr rPtr (by decide)).trans hPtr, (hkr regFp (by decide)).trans hF,
                (hkr rMode (by decide)).trans hMd, (hkr rRem (by decide)).trans hR,
                by det_simp [proZ8, proOuterMid, hS, ht1],
                by have hLoad : (execs (proZ8 ++ proOuterMid) c).data.regs t2 =
                       (execs proZ8 c).data.mem (c.data.regs rMode) := by det_simp [proZ8, proOuterMid]
                   rw [hLoad, hMd, hmr]; simp,
                by det_simp [proZ8, proOuterMid], hscr',
                fun r' hr' => by rw [execs_proOuterMid_mem, execs_proZ8_mem c hS, ht1, ite_eq_right (by omega)]; exact hmsk r' hr',
                fun r' key hr' hkey => by rw [execs_proOuterMid_mem, execs_proZ8_mem c hS, ht1, ite_eq_right (by omega)]; exact hprev r' key hr' hkey,
                fun key hkey => by
                  have hbc : baseCell (21 - (k + 1)) key = 0 := by unfold baseCell; rw [ite_eq_left (by omega)]
                  rw [hbc, execs_proOuterMid_mem, execs_proZ8_mem c hS, ht1, hB, ite_eq_left (by omega)]⟩) le_rfl
        have dPost : DetB (spec := spec) w M p (o + 58) 2
            (InvInner w fp hp x n q0 (21 - (k + 1)) (k + 1) m0 0)
            (execs proOuterPost) (fun _ c3 => InvOuter w fp hp x n q0 m0 k c3) 2 :=
          (det_straight (spec := spec) (w := w) (M := M) (p := p) proOuterPost (o + 58) hbPost).mono'
            (fun c2 hk => by
              det_simp [proOuterPost, hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.2.2.1,
                hk.2.2.2.2.2.2.2.2.2.2.2.2.1]; and_intros <;> fits_close)
            (fun c2 _ ⟨_, hq, hH, hM, hA, hS, hB, hP, hE, hPtr, hF, hMd, hR, ht1, _, _,
              hscr, hmsk, hprev, hcur⟩ _ => by
              have hkr := execs_avoidRegs [regHp, rMask, rAcc, rShift, rBuf, rPos, rEnd, rPtr,
                regFp, t1] proOuterPost c2 (by rfl)
              have hm := execs_noStore proOuterPost c2 (by rfl)
              refine ⟨by omega, (execs_queries _ c2).trans hq, (hkr regHp (by decide)).trans hH,
                (hkr rMask (by decide)).trans hM, (hkr rAcc (by decide)).trans hA,
                (hkr rShift (by decide)).trans hS, (hkr rBuf (by decide)).trans hB,
                (hkr rPos (by decide)).trans hP, (hkr rEnd (by decide)).trans hE,
                (hkr rPtr (by decide)).trans hPtr, (hkr regFp (by decide)).trans hF,
                by det_simp [proOuterPost, hS, hMd]; omega,
                by rw [hkr t1 (by decide), ht1]; omega,
                by det_simp [proOuterPost, hS, hR, Nat.add_sub_cancel],
                hm ▸ hscr, hm ▸ hmsk, fun r' key hr' hkey => by
                  rw [hm]; by_cases hlt : r' < 21 - (k + 1)
                  · exact hprev r' key hlt hkey
                  · rw [show r' = 21 - (k + 1) by omega]; exact hcur key (by omega)⟩) le_rfl
        exact seq_ex (l := 59) (t := 366)
          (seq_ex (l := 57) (t := 364) ⟨_, dZMid⟩
            (proInner15_det (spec := spec) (M := M) (o + 19) hbIn fp hp x n q0 (21 - (k + 1)) (k + 1) m0 hr21 hw hfit))
          ⟨_, dPost⟩
      · exact detVacEx fun _ hk => hle21 hk.1) 21
  exact ⟨gL, hgL.mono' (fun _ h => h) (fun _ _ _ h => h) (by decide)⟩

private def InvRow3 (w fp hp x n q0 : Nat) (m0 : Nat → Nat) (rem : Nat)
    (c : RAMCfg numRegs) : Prop :=
  let aux := hp + 400 + 3 * n
  rem ≤ 11 ∧ c.queries = q0 ∧ c.data.regs regHp = hp ∧ c.data.regs rMask = 2 ^ w - 1 ∧
  c.data.regs rAcc = aux ∧ c.data.regs rShift = 1 ∧ c.data.regs rBuf = 0 ∧
  c.data.regs rPos = 8 ∧ c.data.regs t2 = aux + 394 + 8 * (11 - rem) ∧
  c.data.regs t3 = 221 + (11 - rem) ∧ c.data.regs rRem = rem ∧
  ScratchAfterMeta hp fp x n m0 c.data.mem ∧
  (∀ off, off < 2688 → c.data.mem (aux + off) =
    if 394 ≤ off ∧ off < 394 + 8 * (11 - rem) ∧ (off - 394) % 8 = 0 then
      221 + (off - 394) / 8
    else baseCell (off / 128) (off % 128))

private theorem proRow3_det (o : Nat) (hb : BlockAt p o (proRow3 o))
    (fp hp x n q0 : Nat) (m0 : Nat → Nat)
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * n + 3200)) :
    ∃ g, DetB (spec := spec) w M p o 11 (InvOuter w fp hp x n q0 m0 0) g
      (fun _ c' =>
        c'.queries = q0 ∧ c'.data.regs regHp = hp ∧ c'.data.regs rMask = 2 ^ w - 1 ∧
        c'.data.regs rAcc = hp + 400 + 3 * n ∧ c'.data.regs rShift = 1 ∧
        ScratchAfterMeta hp fp x n m0 c'.data.mem ∧
        (∀ off, off < 2688 → c'.data.mem ((hp + 400 + 3 * n) + off) = afterRow3Aux off)) 72 := by
  obtain ⟨hbPre, hbLp⟩ := blk_split (oB := o + 5) hb
  have dPre : DetB (spec := spec) w M p o 5 (InvOuter w fp hp x n q0 m0 0) (execs proRow3Pre)
      (fun _ c1 => InvRow3 w fp hp x n q0 m0 11 c1) 5 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) proRow3Pre o hbPre).mono'
      (fun c hk => by det_simp [proRow3Pre, hk.2.2.2.2.1]; and_intros <;> fits_close)
      (fun c _ ⟨_, hq, hH, hM, hA, hS, hB, _, _, _, _, _, _, _, hscr, _, hcells⟩ _ => by
        det_simp [InvRow3, proRow3Pre, hq, hH, hM, hA, hS, hB, Nat.sub_self, Nat.mul_zero, Nat.add_zero, le_rfl]
        refine ⟨hscr, fun off hoff => ?_⟩
        rw [ite_eq_right (by omega), show (hp + 400 + 3 * n) + off = (hp + 400 + 3 * n) + 128 * (off / 128) + (off % 128) by omega]
        exact hcells (off / 128) (off % 128) (by omega) (by omega)) le_rfl
  have hbBody : BlockAt p (o + 6) proRow3Body :=
    (show BlockAt p (o + 5) ([RAMInstr.branch (.eq rRem rBuf) (o + 11)] ++
      (proRow3Body ++ [RAMInstr.jump (o + 5)])) from hbLp).right.left
  obtain ⟨gL, hgL⟩ := det_loopBlock (spec := spec) (w := w) (M := M) (p := p)
    (fun _ => 4) (.eq rRem rBuf) proRow3Body (InvRow3 w fp hp x n q0 m0) hbLp (fun _ _ _ h => h)
    (fun _ _ h0 => by simp [condHolds, h0.2.2.2.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.1])
    (fun _ _ _ hk => by simp [condHolds, hk.2.2.2.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.1])
    (fun k => ⟨execs proRow3Body,
      (det_straight (spec := spec) (w := w) (M := M) (p := p) proRow3Body (o + 6) hbBody).mono'
        (fun c ⟨hle, _, _, _, _, hS, _, hP, ht2, ht3, hR, _, _⟩ => by
          det_simp [proRow3Body, hS, hP, ht2, ht3, hR]; and_intros <;> fits_close)
        (fun c _ ⟨hle, hq, hH, hM, hA, hS, hB, hP, ht2, ht3, hR, hscr, hoff_eq⟩ _ => by
          have hscr' := ScratchAfterMeta_upd_hi hscr (a := hp + 400 + 3 * n + 394 + 8 * (11 - (k + 1)))
            (v := 221 + (11 - (k + 1))) (Or.inr (by omega))
          det_simp [InvRow3, proRow3Body, hq, hH, hM, hA, hS, hB, hP, ht2, ht3, hR, Nat.add_sub_cancel]
          refine ⟨by omega, by omega, by omega, by simpa only [Function.update_apply] using hscr',
            fun off hoff => ?_⟩
          by_cases hhit : off = 394 + 8 * (11 - (k + 1))
          · subst hhit; rw [ite_eq_left (by omega), ite_eq_left (by omega)]; omega
          · rw [ite_eq_right (by omega), hoff_eq off hoff]
            by_cases hold : 394 ≤ off ∧ off < 394 + 8 * (11 - (k + 1)) ∧ (off - 394) % 8 = 0
            · rw [ite_eq_left hold, ite_eq_left ⟨hold.1, by omega, hold.2.2⟩]
            · rw [ite_eq_right hold, ite_eq_right (by omega)]) le_rfl⟩) 11
  obtain ⟨gR, hgR⟩ := seq_ex (l := 11) (t := 72) ⟨_, dPre⟩ ⟨gL, hgL⟩ (ht := by decide)
  refine ⟨gR, hgR.mono' (fun _ h => h) (fun _ _ _ ⟨_, hq, hH, hM, hA, hS, _, _, _, _, _, hscr, hoff_eq⟩ =>
    ⟨hq, hH, hM, hA, hS, hscr, fun off hoff => by
      rw [hoff_eq off hoff]; unfold afterRow3Aux
      by_cases hcnd : 394 ≤ off ∧ off ≤ 474 ∧ (off - 394) % 8 = 0
      · rw [ite_eq_left ⟨hcnd.1, by omega, hcnd.2.2⟩, ite_eq_left hcnd]
      · rw [ite_eq_right (by omega), ite_eq_right hcnd]⟩) le_rfl⟩

private theorem execs_data_congr : ∀ (code : List (RAMInstr numRegs)) {c1 c2 : RAMCfg numRegs},
    c1.data = c2.data → (execs code c1).data = (execs code c2).data
  | [], _, _, h => h
  | i :: is, _, _, h => execs_data_congr is (by cases i <;> simp [exec, h])

private theorem safeAll_data_congr {w : Nat} :
    ∀ (code : List (RAMInstr numRegs)) {c1 c2 : RAMCfg numRegs},
      c1.data = c2.data → (SafeAll w code c1 ↔ SafeAll w code c2)
  | [], _, _, _ => Iff.rfl
  | i :: is, _, _, h =>
    and_congr (by cases i <;> simp [Safe, h]) (safeAll_data_congr is (by cases i <;> simp [exec, h]))

private theorem det_codeTree : ∀ (t : CodeTree) (o : Nat), BlockAt p o t.toList →
    ∃ g, DetB (spec := spec) w M p o t.len (SafeAll w t.toList)
      g (fun c c' => c'.queries = c.queries ∧ c'.data = (execs t.toList c).data) t.len
  | .leaf code, o, hb =>
    ⟨execs code, (det_straight (spec := spec) (w := w) (M := M) (p := p) code o hb).mono'
      (fun _ h => h) (fun c _ _ _ => ⟨execs_queries code c, rfl⟩) le_rfl⟩
  | .node l r, o, hb => by
    simp only [CodeTree.toList] at hb
    obtain ⟨hbl, hbr⟩ := blk_split (oB := o + l.toList.length) hb
    rw [CodeTree.toList_length] at hbr
    obtain ⟨gl, dL⟩ := det_codeTree l o hbl; obtain ⟨gr, dR⟩ := det_codeTree r (o + l.len) hbr
    have dL' : DetB (spec := spec) w M p o l.len (SafeAll w (l.toList ++ r.toList)) gl
        (fun c c' => c'.queries = c.queries ∧ c'.data = (execs l.toList c).data ∧ SafeAll w r.toList c') l.len :=
      dL.mono' (fun c h => ((safeAll_append_eq l.toList r.toList c).mp h).1)
        (fun c _ h ⟨hq1, hd1⟩ => ⟨hq1, hd1, (safeAll_data_congr r.toList hd1.symm).mp
          ((safeAll_append_eq l.toList r.toList c).mp h).2⟩) le_rfl
    exact ⟨_, (det_seq dL' dR (fun _ _ _ h => h.2.2)).mono' (fun _ h => h)
      (fun c _ _ ⟨⟨hq1, hd1, _⟩, hq2, hd2⟩ =>
        ⟨hq2.trans hq1, by simp only [CodeTree.toList, execs_append_eq]; exact hd2.trans (execs_data_congr r.toList hd1)⟩)
      le_rfl⟩

private theorem proPatch_det (o : Nat) (hb : BlockAt p o symPatchCode)
    (fp hp x n q0 : Nat) (m0 : Nat → Nat) (hfit : Fits w (hp + 9 * n + 3200)) :
    ∃ g, DetB (spec := spec) w M p o 380
      (fun c => c.queries = q0 ∧ c.data.regs regHp = hp ∧ c.data.regs rMask = 2 ^ w - 1 ∧
        c.data.regs rAcc = hp + 400 + 3 * n ∧ c.data.regs rShift = 1 ∧
        ScratchAfterMeta hp fp x n m0 c.data.mem ∧
        (∀ off, off < 2688 → c.data.mem ((hp + 400 + 3 * n) + off) = afterRow3Aux off))
      g
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regHp = hp ∧ c'.data.regs rMask = 2 ^ w - 1 ∧
        c'.data.regs rAcc = hp + 400 + 3 * n ∧ (∀ a, a < hp → c'.data.mem a = m0 a) ∧
        c'.data.mem hp = 1 ∧ (∀ k, 1 ≤ k → k ≤ 113 → c'.data.mem (hp + k) = 0) ∧
        c'.data.mem (hp + 114) = n ∧ c'.data.mem (hp + 115) = fp ∧
        c'.data.mem (hp + 116) = hp ∧ c'.data.mem (hp + 117) = x + 1 ∧
        (∀ k, 130 ≤ k → k ≤ 152 → c'.data.mem (hp + k) = 0) ∧
        KeyTableAt c'.data.mem hp (hp + 400 + 3 * n)) 380 := by
  have hTreeSound : ∀ c : RAMCfg numRegs,
      c.data.regs regHp = hp → c.data.regs rAcc = hp + 400 + 3 * n → c.data.regs rShift = 1 →
      SafeAll w symPatchTree.toList c ∧ SymMatch hp n c.data.regs c.data.mem symFinal (execs symPatchCode c) := by
    intro c hH hA hS
    have hInit : SymMatch hp n c.data.regs c.data.mem symInit c :=
      ⟨fun r => (by
        fin_cases r <;> simp only [SymRegs.get, symInit, SymVal.eval, SymVal.wf]
        all_goals
          first
          | rfl
          | exact ⟨by simpa [regHp] using hH, rfl⟩
          | exact ⟨by simpa [rAcc] using hA, rfl⟩
          | exact ⟨by simpa [rShift] using hS, rfl⟩),
       fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
    obtain ⟨hs1, hs2⟩ := symExecTree_sound symPatchTree hfit hInit symExecTree_patch_eq
    exact ⟨hs1, symPatchTree_toList ▸ hs2⟩
  obtain ⟨gT, dT⟩ := det_codeTree (spec := spec) (w := w) (M := M) (p := p) symPatchTree o
    (by rwa [symPatchTree_toList])
  rw [show symPatchTree.len = 380 by simp [symPatchTree, CodeTree.len]] at dT
  refine ⟨gT, dT.mono' (fun c ⟨_, hH, _, hA, hS, _, _⟩ => (hTreeSound c hH hA hS).1)
    (fun c _ ⟨hq, hH, hM, hA, hS, hscr, haux⟩ ⟨hq', hd'⟩ => ?_) le_rfl⟩
  set c' := gT c
  rw [symPatchTree_toList] at hd'
  have hr_eq : c'.data.regs = (execs symPatchCode c).data.regs := congrArg (·.regs) hd'
  have hm_eq : c'.data.mem = (execs symPatchCode c).data.mem := congrArg (·.mem) hd'
  obtain ⟨_, hmF⟩ := hTreeSound c hH hA hS
  let aux := hp + 400 + 3 * n
  have hrH := hmF.reg_match regHp; dsimp only [SymRegs.get, regHp] at hrH; rw [symFinal_regHp] at hrH
  have hrA := hmF.reg_match rAcc; dsimp only [SymRegs.get, rAcc] at hrA; rw [symFinal_rAcc] at hrA
  have hrM := hmF.reg_match rMask; dsimp only [SymRegs.get, rMask] at hrM; rw [symFinal_rMask] at hrM
  have hAuxCell : ∀ off, off < 2688 → c'.data.mem (aux + off) = (fastFinalAuxSym off).eval hp aux := by
    intro off hoff; rw [hm_eq, fastFinalAuxSym_eq, hmF.mem_aux off (by omega)]; unfold finalAuxSym
    cases Trie.get 12 symFinal.auxMem off
    · simp [SymVal.eval, haux off hoff]
    · rfl
  have hHpCell : ∀ off, 119 ≤ off → off ≤ 129 → c'.data.mem (hp + off) = (finalHpSym off).eval hp aux := by
    intro off h1 h2; rw [hm_eq, hmF.mem_hp off h1 h2]; unfold finalHpSym
    cases Trie.get 9 symFinal.hpMem off
    · simp [SymVal.eval, hscr.mem_z2 off h1 (by omega)]
    · rfl
  have hOut : ∀ a, (a < hp + 119 ∨ (hp + 129 < a ∧ a < aux) ∨ aux + 2700 ≤ a) →
      c'.data.mem a = c.data.mem a := fun a ha => by rw [hm_eq]; exact hmF.mem_out a ha
  refine ⟨hq'.trans hq, by rw [hr_eq]; simpa [SymVal.eval, regHp] using hrH.1, by rw [hr_eq]; exact hrM.trans hM,
    by rw [hr_eq]; simpa [SymVal.eval, rAcc] using hrA.1,
    fun a ha => (hOut a (Or.inl (by omega))).trans (hscr.mem_low a ha),
    (hOut hp (Or.inl (by omega))).trans hscr.mem_gen,
    fun k h1 h2 => (hOut (hp + k) (Or.inl (by omega))).trans (hscr.mem_z1 k h1 h2),
    (hOut (hp + 114) (Or.inl (by omega))).trans hscr.mem_114,
    (hOut (hp + 115) (Or.inl (by omega))).trans hscr.mem_115,
    (hOut (hp + 116) (Or.inl (by omega))).trans hscr.mem_116,
    (hOut (hp + 117) (Or.inl (by omega))).trans hscr.mem_117,
    fun k h1 h2 => (hOut (hp + k) (Or.inr (Or.inl ⟨by omega, by omega⟩))).trans (hscr.mem_z2 k (by omega) h2),
    { aux_cached := (hOut (hp + 118) (Or.inl (by omega))).trans hscr.mem_118
      unk_cached := (hOut (hp + 254) (Or.inr (Or.inl ⟨by omega, by omega⟩))).trans hscr.mem_254
      uc_cached  := (hOut (hp + 255) (Or.inr (Or.inl ⟨by omega, by omega⟩))).trans hscr.mem_255
      unk_cells := fun wt hwt => by
        rw [show aux + 912 + wt = aux + (912 + wt) by omega, hAuxCell (912 + wt) (by omega),
          SymVal.eq_of_beq ((allTree_iff 3 0 _).mp chk_unk_cells wt (by omega) (by omega)), ← fastUnkWt_eq]; rfl
      key_cells := fun r key hr hk => by
        rw [show aux + 128 * r + key = aux + (128 * r + key) by omega, hAuxCell (128 * r + key) (by omega)]
        have h1 := (allTree_iff 5 0 _).mp chk_key_cells r (by omega) (by omega)
        simp only [Nat.ble_eq.mpr hr, ↓reduceIte] at h1
        have h2 := (allTree_iff 7 0 _).mp h1 key (by omega) (by omega)
        simp only [Nat.ble_eq.mpr hk, ↓reduceIte] at h2
        rw [SymVal.eq_of_beq h2, symKeyTableCell_eval]
      meta_cells := fun r hr => by
        rw [show aux + 128 * r + 126 = aux + (128 * r + 126) by omega, hAuxCell (128 * r + 126) (by omega)]
        have h := (allTree_iff 5 0 _).mp chk_meta_cells r (by omega) (by omega)
        simp only [Nat.ble_eq.mpr hr, ↓reduceIte] at h
        rw [SymVal.eq_of_beq h, ← fastRowMeta_eq]; rfl
      flag_cells := fun r hr1 hr5 => by
        rw [show aux + 128 * r + 127 = aux + (128 * r + 127) by omega, hAuxCell (128 * r + 127) (by omega)]
        have h := (allTree_iff 3 0 _).mp chk_flag_cells r (by omega) (by omega)
        simp only [show (Nat.ble 1 r && Nat.ble r 5) = true by simp [Nat.ble_eq, hr1, hr5], ↓reduceIte] at h
        rw [SymVal.eq_of_beq h, ← fastRowFlag_eq]; rfl
      chk_ptrs := fun vt hvt1 hvt11 => by
        rw [show hp + 118 + vt = hp + (118 + vt) by omega, hHpCell (118 + vt) (by omega) (by omega)]
        have h := (allTree_iff 4 0 _).mp chk_chk_ptrs vt (by omega) (by omega)
        simp only [show (Nat.ble 1 vt && Nat.ble vt 11) = true by simp [Nat.ble_eq, hvt1, hvt11], ↓reduceIte] at h
        rw [SymVal.eq_of_beq h, fastRowOf7_eq hvt1 hvt11]; rfl
      uc_ptrs := fun vt hvt => by
        rw [show aux + 2688 + vt = aux + (2688 + vt) by omega, hm_eq, hmF.mem_aux (2688 + vt) (by omega)]
        have hsome := (allTree_iff 4 0 _).mp chk_uc_some vt (by omega) (by omega)
        have hptr := (allTree_iff 4 0 _).mp chk_uc_ptrs vt (by omega) (by omega)
        simp only [Nat.ble_eq.mpr hvt, ↓reduceIte] at hsome hptr
        have heq := SymVal.eq_of_beq hptr; unfold fastFinalAuxSym at heq
        cases hg : Trie.get 12 symFinal.auxMem (2688 + vt) with
        | none => simp [hg] at hsome
        | some v => simp only [hg, Option.getD_some] at heq; rw [heq, fastRowOf10_eq hvt]; rfl }⟩

private theorem proFin_det (o : Nat) (hb : BlockAt p o (proFin w))
    {hb0 fp hp x q0 : Nat} {m0 : Nat → Nat} {bs : Bytes}
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200)) :
    DetB (spec := spec) w M p o 25
      (fun c => c.queries = q0 ∧ c.data.regs regHp = hp ∧ c.data.regs rMask = 2 ^ w - 1 ∧
        c.data.regs rAcc = hp + 400 + 3 * bs.length ∧ (∀ a, a < hp → c.data.mem a = m0 a) ∧
        c.data.mem hp = 1 ∧ (∀ k, 1 ≤ k → k ≤ 113 → c.data.mem (hp + k) = 0) ∧
        c.data.mem (hp + 114) = bs.length ∧ c.data.mem (hp + 115) = fp ∧
        c.data.mem (hp + 116) = hp ∧ c.data.mem (hp + 117) = x + 1 ∧
        (∀ k, 130 ≤ k → k ≤ 152 → c.data.mem (hp + k) = 0) ∧
        KeyTableAt c.data.mem hp (hp + 400 + 3 * bs.length))
      (execs (proFin w))
      (fun _ c' => SpqrStateInv w fp hp x bs.length q0 m0 (spqrMInit bs.length) c') 25 := by
  obtain ⟨_, _, hxh⟩ := blob_facts (by omega) hBlob
  have hx1_lt_hp : x + 1 < hp := by generalize (9 * bs.length) / w = qd at hxh; omega
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (proFin w) o hb).mono'
    (fun c ⟨_, hH, hM, _, hlow, _, _, h114, _, _, h117, _, _⟩ => by
      have hmw : (c.data.mem (x + 1) &&& (2 ^ w - 1)) < 2 ^ w := by
        rw [and_two_pow_sub_one]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
      det_simp [proFin, hH, hM, h114, h117, Nat.mul_zero, Nat.zero_div, Nat.zero_mod,
        Nat.sub_zero, Nat.add_zero, Nat.shiftRight_zero]
      and_intros <;> first | exact hmw | fits_close)
    (fun c _ ⟨hq, hH, hM, hA, hlow, hgen, hz1, h114, h115, h116, h117, hz2, htbl⟩ _ => ?_) le_rfl
  have hmem_eq : (execs (proFin w) c).data.mem = c.data.mem := execs_noStore (proFin w) c (by rfl)
  have hmx1 : c.data.mem (x + 1) = m0 (x + 1) := hlow (x + 1) hx1_lt_hp
  refine ⟨spqrMInit_inv bs.length, ⟨fun _ hc => by simp [spqrMInit] at hc, fun _ _ _ _ => rfl⟩,
    fun _ _ _ _ => rfl, spqrMInit_targetCtxInv bs.length, spqrMInit_fusedInv bs.length,
    { queries_eq := (execs_queries _ c).trans hq
      reg_hp := by det_simp [proFin, hH]
      hp_dyn_lo := by det_simp [proFin, hH]; omega
      hp_dyn_hi := by det_simp [proFin, spqrMInit, hH]; omega
      reg_w := by det_simp [proFin]
      reg_mask := by det_simp [proFin, hM]
      reg_end := by det_simp [proFin, spqrMInit, hH]; omega
      reg_pos := by det_simp [proFin, spqrMInit]
      reg_depth := by det_simp [proFin, spqrMInit, hH, h114]
      reg_mode := by det_simp [proFin, spqrMInit, encMT]
      reg_acc := by det_simp [proFin, spqrMInit, encCtx, rowOf, hA, Nat.mul_zero, Nat.add_zero]
      reg_shift := by det_simp [proFin, spqrMInit]
      mem_low := hmem_eq ▸ hlow
      vn_slots := fun k h1 h2 => hmem_eq ▸ hz1 k h1 (by omega)
      ch_slots := fun k h1 h2 => hmem_eq ▸ hz1 k (by omega) (by omega)
      acc_slot := hmem_eq ▸ hz1 9 (by decide) (by decide)
      err_slot := hmem_eq ▸ hz1 112 (by decide) (by decide)
      saved_ctx := fun hg => by simp [spqrMInit] at hg
      top_slot := hmem_eq ▸ h114, fp_slot := hmem_eq ▸ h115
      link_slot := by rw [hmem_eq, spqrMInit]; simpa using h116
      x1_slot := hmem_eq ▸ h117, msg_stk := trivial
      grp_stk := fun _ _ hj2 => by simp [spqrMInit] at hj2; omega
      v1_rel := by
        rw [hmem_eq]
        exact {
          gen_pos := ⟨by rw [hgen], by rw [hgen]; simp [spqrMInit]⟩
          slot80 := hz1 80 (by decide) (by decide), slot81 := hz1 81 (by decide) (by decide)
          stamps_le := fun k h1 h2 => by rw [show hp + 49 + k = hp + (49 + k) by omega, hz2 (49 + k) (by omega) (by omega), hgen]; decide
          scalars := fun k hk => by
            have hk_rng : 82 ≤ k ∧ k ≤ 103 := by unfold isV1ScalarSlot at hk; omega
            rw [show hp + 49 + k = hp + (49 + k) by omega, hz2 (49 + k) (by omega) (by omega), hgen]
            exact ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, fun _ => hz1 k (by omega) (by omega)⟩⟩
          enc_le := by rw [hz1 95 (by decide) (by decide), hgen]; decide
          enc_on := fun h => by simp [spqrMInit] at h
          enc_off := fun _ => by rw [hz1 95 (by decide) (by decide), hgen]; exact ⟨by decide, fun _ => ⟨rfl, hz1 97 (by decide) (by decide), hz1 98 (by decide) (by decide)⟩⟩
          dec_le := by rw [hz1 99 (by decide) (by decide), hgen]; decide
          dec_on := fun h => by simp [spqrMInit] at h
          dec_off := fun _ => by rw [hz1 99 (by decide) (by decide), hgen]; exact ⟨by decide, fun _ => ⟨rfl, hz1 102 (by decide) (by decide)⟩⟩ }
      tbl_rel := hmem_eq ▸ htbl },
    fun _ => by det_simp [SmBufSync, spqrMInit, proFin, hH, hM, h114, h117, hmx1, Nat.mul_zero,
      Nat.zero_div, Nat.zero_mod, Nat.sub_zero, Nat.add_zero, Nat.shiftRight_zero, and_self]⟩

/-- Complete `DetB` specification of `spqrPrologue` (606 instructions, `≤ 8678` steps). -/
theorem spqrPrologue_det (dst o : Nat) (hb : BlockAt p o (spqrPrologue w dst o))
    {hb0 fp hp x q0 : Nat} {m0 : Nat → Nat} {bs : Bytes}
    (hw : 64 ≤ w) (hfp : fp + dst + 1 < hp)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200)) :
    ∃ g, DetB (spec := spec) w M p o 606
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem (fp + dst + 1) = x ∧ ∀ a, a < hp → c.data.mem a = m0 a)
      g
      (fun _ c' => SpqrStateInv w fp hp x bs.length q0 m0 (spqrMInit bs.length) c')
      8678 := by
  obtain ⟨hbSP, hbFin⟩ := blk_split (oB := o + 581)
    (show BlockAt p o ((proSetup w dst o ++ symPatchCode) ++ proFin w) by
      simpa only [spqrPrologue, symPatchCode, List.append_assoc] using hb)
  obtain ⟨hbSet, hbPat⟩ := blk_split (oB := o + 201) hbSP
  obtain ⟨hbSO, hbR3⟩ := blk_split (oB := o + 190)
    (show BlockAt p o ((proHdr w dst ++ proZLoop (o + 23) ++
        (proMeta ++ proMaskSetupA ++ proMaskSetupB ++ proMaskInit) ++
        proOuter21 (o + 129)) ++ proRow3 (o + 190)) by
      simpa only [proSetup, List.append_assoc] using hbSet)
  obtain ⟨hbSM, hbO21⟩ := blk_split (oB := o + 129) hbSO
  obtain ⟨hbHZ, hbMM⟩ := blk_split (oB := o + 42) hbSM
  obtain ⟨hbHdr, hbZ⟩ := blk_split (oB := o + 23) hbHZ
  exact seq_ex (l := 606) (t := 8678)
    (seq_ex (l := 581) (t := 8653)
      (seq_ex (l := 201) (t := 8273)
        (seq_ex (l := 190) (t := 8201)
          (seq_ex (l := 129) (t := 472)
            (seq_ex (l := 42) (t := 385)
              ⟨_, proHdr_det (spec := spec) (M := M) dst o hbHdr hw hfp hBlob hfit⟩
              (proZLoop_det (spec := spec) (M := M) (o + 23) hbZ fp hp x bs.length q0 m0 hw hfit))
            (proMetaMask_det (spec := spec) (M := M) (o + 42) hbMM fp hp x bs.length q0 m0 hw hfit))
          (proOuter21_det (spec := spec) (M := M) (o + 129) hbO21 fp hp x bs.length q0 m0 hw hfit))
        (proRow3_det (spec := spec) (M := M) (o + 190) hbR3 fp hp x bs.length q0 m0 hw hfit))
      (proPatch_det (spec := spec) (M := M) (o + 201) hbPat fp hp x bs.length q0 m0 hfit))
    ⟨_, proFin_det (spec := spec) (M := M) (o + 581) hbFin hw hBlob hfit⟩

end PrologueProof

end Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePrologue
