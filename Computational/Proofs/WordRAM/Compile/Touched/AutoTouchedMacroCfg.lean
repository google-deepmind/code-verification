/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroMono  -- proof-setup: allow-public-import

/-!
# Shift-Normalized Reflective CFG Engine (`AutoTouchedMacroCfg`)

Single-pass `O(n)` reflective CFG verifier for arbitrary Word-RAM blocks containing nested
`iteCode`, `while` loops, `jump`, `branch`, signed frame/scratch loads & stores (`fReg + off`),
rate-bounded heap bump allocations (`hReg + off` with per-PC slack), secondary struct pointers
(`rOff`), and bit-stream writers (`dReg + pReg / wReg + off` with rate-bounded cursor `pReg`).

Key trick: shift-normalize `code = shiftCode o code0` (where `code0` is at `o = 0`, zero free PC
variables!) so `cfgCheck S code0 = true` discharges in milliseconds via `by decide` even for
500-instruction control-flow graphs with arbitrary free entry PC `o : Nat`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCfg

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond)
open Computational.Proofs.WordRAM.RamLib.Run (runIn runIn_eq_ite InR)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Prims (exec)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore (runIn_jump_inv
  runIn_branch_inv runIn_simple_step_inv)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroMono (MonoPT)

/-! ## §1. Shift-Normalized Instructions and Code -/

section Shift

variable {r : Nat}

@[expose] def shiftInstr (δ : Nat) : RAMInstr r → RAMInstr r
  | .jump t => .jump (δ + t)
  | .branch c t => .branch c (δ + t)
  | i => i

@[expose] def shiftCode (δ : Nat) (cs : List (RAMInstr r)) : List (RAMInstr r) :=
  cs.map (shiftInstr δ)

@[simp] theorem shiftCode_nil (δ : Nat) : shiftCode (r := r) δ [] = [] := rfl
@[simp] theorem shiftCode_cons (δ : Nat) (i : RAMInstr r) (is : List (RAMInstr r)) :
    shiftCode δ (i :: is) = shiftInstr δ i :: shiftCode δ is := rfl
@[simp] theorem shiftCode_append (δ : Nat) (a b : List (RAMInstr r)) :
    shiftCode δ (a ++ b) = shiftCode δ a ++ shiftCode δ b := List.map_append
@[simp] theorem shiftCode_length (δ : Nat) (cs : List (RAMInstr r)) :
    (shiftCode δ cs).length = cs.length := by simp [shiftCode]

@[simp] theorem shiftCode_iteCode (δ o : Nat)
    (cnd : RAMCond Computational.Proofs.WordRAM.Compile.Interface.numRegs)
    (e t : List (RAMInstr Computational.Proofs.WordRAM.Compile.Interface.numRegs)) :
    shiftCode δ (iteCode cnd e t o) = iteCode cnd (shiftCode δ e) (shiftCode δ t) (δ + o) := by
  simp only [iteCode, shiftCode_cons, shiftCode_append, shiftInstr, shiftCode_length, Nat.add_assoc]

theorem shiftCode_getElem (δ : Nat) (cs : List (RAMInstr r)) (k : Nat) (hk : k < cs.length) :
    (shiftCode δ cs)[k]'(by simp [hk]) = shiftInstr δ (cs[k]'hk) := by simp [shiftCode]

end Shift

/-! ## §2. Unified CFG Abstract Domain and Single-Pass Checker -/

inductive CfgVal where
  | top
  | k (n : Nat)
  | fOff (d : Int)    -- reg = fVal + d  (with -(minNeg : Int) ≤ d)
  | hOff (d : Nat)    -- useH ∧ reg = c.data.regs hReg + d
  | rOff (d : Nat)    -- reg = rVal + d
  | wVal              -- useP ∧ reg = w
  | dOff (d : Nat)    -- useP ∧ reg = dVal + d
  | pOff (d : Nat)    -- useP ∧ reg = c.data.regs pReg + d
  | divW              -- useP ∧ reg = c.data.regs pReg / w
  | sOff (d : Nat)    -- useP ∧ reg = dVal + c.data.regs pReg / w + d
  deriving DecidableEq, Repr

structure CfgSpec (r : Nat) where
  fReg : Fin r
  hReg : Fin r
  wReg : Fin r
  dReg : Fin r
  pReg : Fin r
  useH : Bool := false
  useP : Bool := false
  minNeg : Nat := 0
  maxH : Nat := 0
  maxR : Nat := 0
  maxS : Nat := 2
  initHSlack : Nat := 20
  maxHSlack : Nat := 40
  rateH : Nat := 1
  rateP : Nat := 32
  resSlot : Option Int := none
  rReg : Option (Fin r) := none
  keep : Fin r → Bool
  allowFRd : Int → Bool
  allowFWr : Int → Bool

structure CfgSt (r : Nat) where
  regs : Fin r → CfgVal
  hSlack : Nat

@[expose] def cfgInit {r : Nat} (S : CfgSpec r) : CfgSt r :=
  { regs := fun i =>
      if i == S.fReg then .fOff 0
      else if S.useH && i == S.hReg then .hOff 0
      else if S.useP && i == S.wReg then .wVal
      else if S.useP && i == S.dReg then .dOff 0
      else if S.useP && i == S.pReg then .pOff 0
      else if S.rReg == some i then .rOff 0
      else .top
    hSlack := S.initHSlack }

@[expose] def cfgSet {r : Nat} (regs : Fin r → CfgVal) (d : Fin r) (v : CfgVal) : Fin r → CfgVal :=
  fun i => if i == d then v else regs i

@[expose] def cfgClearH {r : Nat} (hReg : Fin r) (regs : Fin r → CfgVal) : Fin r → CfgVal :=
  fun i =>
    if i == hReg then .hOff 0
    else match regs i with
      | .hOff _ => .top
      | v => v

@[expose] def cfgClearP {r : Nat} (pReg : Fin r) (regs : Fin r → CfgVal) : Fin r → CfgVal :=
  fun i =>
    if i == pReg then .pOff 0
    else match regs i with
      | .pOff _ | .divW | .sOff _ => .top
      | v => v

@[expose] def cfgEvalBin (minNeg : Nat) (op : RAMBinOp) (va vb : CfgVal) : CfgVal :=
  match op, va, vb with
  | .add, .k a, .k b => .k (a + b)
  | .add, .fOff d, .k b => .fOff (d + b)
  | .add, .k a, .fOff d => .fOff (d + a)
  | .add, .hOff d, .k b => .hOff (d + b)
  | .add, .k a, .hOff d => .hOff (d + a)
  | .add, .rOff d, .k b => .rOff (d + b)
  | .add, .k a, .rOff d => .rOff (d + a)
  | .add, .dOff d, .k b => .dOff (d + b)
  | .add, .k a, .dOff d => .dOff (d + a)
  | .add, .pOff d, .k b => .pOff (d + b)
  | .add, .k a, .pOff d => .pOff (d + a)
  | .add, .dOff d, .divW => .sOff d
  | .add, .divW, .dOff d => .sOff d
  | .add, .sOff d, .k b => .sOff (d + b)
  | .add, .k a, .sOff d => .sOff (d + a)
  | .sub, .k a, .k b => .k (a - b)
  | .sub, .fOff d, .k b => if -(minNeg : Int) ≤ d - b then .fOff (d - b) else .top
  | .sub, .hOff d, .k b => if b ≤ d then .hOff (d - b) else .top
  | .sub, .rOff d, .k b => if b ≤ d then .rOff (d - b) else .top
  | .sub, .dOff d, .k b => if b ≤ d then .dOff (d - b) else .top
  | .mul, .k a, .k b => .k (a * b)
  | .div, .pOff 0, .wVal => .divW
  | _, _, _ => .top

@[expose] def cfgCanWriteReg {r : Nat} (S : CfgSpec r) (d : Fin r) : Bool :=
  !S.keep d && (d != S.fReg) &&
    (!S.useP || (d != S.wReg && d != S.dReg)) &&
    (S.rReg != some d)

@[expose] def cfgStepAssign {r : Nat} (S : CfgSpec r) (st : CfgSt r) (d : Fin r) (v : CfgVal) :
    Option (CfgSt r) :=
  if !cfgCanWriteReg S d then none
  else if S.useH && d == S.hReg then
    match v with
    | .hOff dh =>
      let ns := (st.hSlack + dh) - S.rateH
      if dh ≤ S.maxH && ns ≤ S.maxHSlack then
        some { regs := cfgClearH S.hReg st.regs, hSlack := ns }
      else none
    | _ => none
  else if S.useP && d == S.pReg then
    match v with
    | .pOff dp =>
      if dp ≤ S.rateP then
        some { regs := cfgClearP S.pReg st.regs, hSlack := st.hSlack - S.rateH }
      else none
    | _ => none
  else
    some { regs := cfgSet st.regs d v, hSlack := st.hSlack - S.rateH }

@[expose] def cfgStep {r : Nat} (S : CfgSpec r) (hi : Nat) (st : CfgSt r) (i : RAMInstr r) :
    Option (CfgSt r) :=
  match i with
  | .const d n => cfgStepAssign S st d (.k n)
  | .copy d s => cfgStepAssign S st d (st.regs s)
  | .bin op d a b => cfgStepAssign S st d (cfgEvalBin S.minNeg op (st.regs a) (st.regs b))
  | .load d a =>
    if !cfgCanWriteReg S d || (S.useH && d == S.hReg) || (S.useP && d == S.pReg) then none
    else
      match st.regs a with
      | .fOff off =>
        if S.allowFRd off then
          let rv := match S.resSlot with | some rs => if off == rs then .rOff 0 else .top | none => .top
          some { regs := cfgSet st.regs d rv, hSlack := st.hSlack - S.rateH }
        else none
      | .hOff off =>
        if S.useH && off ≤ S.maxH then
          some { regs := cfgSet st.regs d .top, hSlack := st.hSlack - S.rateH }
        else none
      | .rOff off =>
        if off ≤ S.maxR then
          some { regs := cfgSet st.regs d .top, hSlack := st.hSlack - S.rateH }
        else none
      | .sOff off =>
        if S.useP && off ≤ S.maxS then
          some { regs := cfgSet st.regs d .top, hSlack := st.hSlack - S.rateH }
        else none
      | _ => none
  | .store a _ =>
    match st.regs a with
    | .fOff off =>
      if S.allowFWr off then some { st with hSlack := st.hSlack - S.rateH } else none
    | .hOff off =>
      if S.useH && off ≤ S.maxH then some { st with hSlack := st.hSlack - S.rateH } else none
    | .rOff off =>
      if off ≤ S.maxR then some { st with hSlack := st.hSlack - S.rateH } else none
    | .sOff off =>
      if S.useP && off ≤ S.maxS then some { st with hSlack := st.hSlack - S.rateH } else none
    | _ => none
  | .jump tgt =>
    if tgt ≤ hi && st.hSlack - S.rateH ≤ S.initHSlack then some (cfgInit S) else none
  | .branch _ tgt =>
    if tgt ≤ hi && st.hSlack - S.rateH ≤ S.initHSlack then some (cfgInit S) else none
  | _ => none

@[expose] def cfgTargets {r : Nat} : List (RAMInstr r) → List Nat
  | [] => []
  | .jump tgt :: rest => tgt :: cfgTargets rest
  | .branch _ tgt :: rest => tgt :: cfgTargets rest
  | _ :: rest => cfgTargets rest

@[expose] def cfgAux {r : Nat} (S : CfgSpec r) (hi : Nat) (tgts : List Nat) :
    Nat → CfgSt r → List (RAMInstr r) → Bool
  | _, st, [] => decide (st.hSlack ≤ S.initHSlack)
  | pc, st, i :: rest =>
    if tgts.contains pc then
      if st.hSlack ≤ S.initHSlack then
        match cfgStep S hi (cfgInit S) i with
        | some nst => cfgAux S hi tgts (pc + 1) nst rest
        | none => false
      else false
    else
      match cfgStep S hi st i with
      | some nst => cfgAux S hi tgts (pc + 1) nst rest
      | none => false

@[expose] def cfgCheck {r : Nat} (S : CfgSpec r) (code0 : List (RAMInstr r)) : Bool :=
  (!S.useH || !S.useP || (S.hReg != S.pReg)) &&
    decide (S.initHSlack ≤ S.maxHSlack) &&
    cfgAux S code0.length (cfgTargets code0) 0 (cfgInit S) code0

/-! ## §3. Soundness Proof -/

private def cfgStAt {r : Nat} (S : CfgSpec r) (hi : Nat) (tgts : List Nat) :
    Nat → CfgSt r → List (RAMInstr r) → Nat → CfgSt r
  | _, st, [], _ => st
  | pc, st, i :: rest, k =>
    let st0 := if tgts.contains pc then cfgInit S else st
    match k with
    | 0 => st0
    | k' + 1 =>
      match cfgStep S hi st0 i with
      | some nst => cfgStAt S hi tgts (pc + 1) nst rest k'
      | none => cfgInit S

private theorem cfgAux_step {r : Nat} (S : CfgSpec r) (hi : Nat) (tgts : List Nat) :
    ∀ (pc : Nat) (st : CfgSt r) (code : List (RAMInstr r)),
      cfgAux S hi tgts pc st code = true →
      ∀ (k : Nat) (hk : k < code.length),
        ∃ nst,
          cfgStep S hi (cfgStAt S hi tgts pc st code k) (code[k]'hk) = some nst ∧
          (k + 1 = code.length → nst.hSlack ≤ S.initHSlack) ∧
          (∀ _hk1 : k + 1 < code.length,
            if tgts.contains (pc + (k + 1)) then
              nst.hSlack ≤ S.initHSlack ∧ cfgStAt S hi tgts pc st code (k + 1) = cfgInit S
            else
              cfgStAt S hi tgts pc st code (k + 1) = nst) ∧
          (tgts.contains (pc + k) = true → cfgStAt S hi tgts pc st code k = cfgInit S)
  | _, _, [], _, _, hk => by simp at hk
  | pc, st, i :: rest, hchk, 0, _ => by
    simp only [cfgAux] at hchk
    have hst : ∃ nst, cfgStep S hi (if tgts.contains pc then cfgInit S else st) i = some nst ∧
        cfgAux S hi tgts (pc + 1) nst rest = true := by
      by_cases ht : tgts.contains pc = true
      · simp only [ht, ↓reduceIte] at hchk ⊢
        by_cases hsl : st.hSlack ≤ S.initHSlack
        · simp only [hsl, ↓reduceIte] at hchk
          cases hs : cfgStep S hi (cfgInit S) i with
          | none => rw [hs] at hchk; simp at hchk
          | some nst => rw [hs] at hchk; exact ⟨nst, rfl, hchk⟩
        · simp only [hsl, ↓reduceIte] at hchk; cases hchk
      · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
        cases hs : cfgStep S hi st i with
        | none => rw [hs] at hchk; simp at hchk
        | some nst => rw [hs] at hchk; exact ⟨nst, rfl, hchk⟩
    obtain ⟨nst, hs, hrest⟩ := hst
    refine ⟨nst, by simpa only [cfgStAt, List.getElem_cons_zero] using hs, fun hlen => ?_, fun hk1 => ?_, fun ht => ?_⟩
    · cases rest with
      | nil => simpa [cfgAux] using hrest
      | cons _ _ => simp at hlen
    · cases rest with
      | nil => simp at hk1
      | cons i2 r2 =>
        simp only [cfgStAt, hs]
        by_cases ht1 : tgts.contains (pc + 1) = true
        · simp only [ht1, ↓reduceIte]
          simp only [cfgAux, ht1, ↓reduceIte] at hrest
          by_cases hsl : nst.hSlack ≤ S.initHSlack
          · exact ⟨hsl, trivial⟩
          · simp only [hsl, ↓reduceIte] at hrest; cases hrest
        · simp only [ht1, Bool.false_eq_true, ↓reduceIte]
    · simp only [cfgStAt, Nat.add_zero] at ht ⊢; simp only [ht, ↓reduceIte]
  | pc, st, i :: rest, hchk, k + 1, hk => by
    simp only [cfgAux] at hchk
    have hst : ∃ nst, cfgStep S hi (if tgts.contains pc then cfgInit S else st) i = some nst ∧
        cfgAux S hi tgts (pc + 1) nst rest = true := by
      by_cases ht : tgts.contains pc = true
      · simp only [ht, ↓reduceIte] at hchk ⊢
        by_cases hsl : st.hSlack ≤ S.initHSlack
        · simp only [hsl, ↓reduceIte] at hchk
          cases hs : cfgStep S hi (cfgInit S) i with
          | none => rw [hs] at hchk; simp at hchk
          | some nst => rw [hs] at hchk; exact ⟨nst, rfl, hchk⟩
        · simp only [hsl, ↓reduceIte] at hchk; cases hchk
      · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
        cases hs : cfgStep S hi st i with
        | none => rw [hs] at hchk; simp at hchk
        | some nst => rw [hs] at hchk; exact ⟨nst, rfl, hchk⟩
    obtain ⟨nst, hs, hrest⟩ := hst
    obtain ⟨na, h1, h2, h3, h4⟩ := cfgAux_step S hi tgts (pc + 1) nst rest hrest k (by simp at hk; omega)
    refine ⟨na, by simpa only [cfgStAt, hs, List.getElem_cons_succ] using h1,
      fun hlen => h2 (by simp at hlen; omega), fun hk1 => ?_, fun ht => ?_⟩
    · have := h3 (by simp at hk1; omega)
      simpa only [cfgStAt, hs, show pc + 1 + (k + 1) = pc + (k + 1 + 1) by omega] using this
    · have := h4 (by simpa only [show pc + 1 + k = pc + (k + 1) by omega] using ht)
      simpa only [cfgStAt, hs] using this

private theorem cfgTargets_mem_jump {r : Nat} :
    ∀ (code : List (RAMInstr r)) (k : Nat) (hk : k < code.length) (tgt : Nat),
      code[k]'hk = .jump tgt → (cfgTargets code).contains tgt = true
  | [], _, hk, _, _ => by simp at hk
  | .jump t :: _, 0, _, tgt, h => by simp only [List.getElem_cons_zero, RAMInstr.jump.injEq] at h; subst h; simp [cfgTargets]
  | .branch _ _ :: _, 0, _, _, h => by simp at h
  | .const _ _ :: _, 0, _, _, h => by simp at h
  | .copy _ _ :: _, 0, _, _, h => by simp at h
  | .bin _ _ _ _ :: _, 0, _, _, h => by simp at h
  | .load _ _ :: _, 0, _, _, h => by simp at h
  | .store _ _ :: _, 0, _, _, h => by simp at h
  | .rand _ _ :: _, 0, _, _, h => by simp at h
  | .query _ _ _ _ :: _, 0, _, _, h => by simp at h
  | .macro _ _ _ _ _ :: _, 0, _, _, h => by simp at h
  | .halt _ _ :: _, 0, _, _, h => by simp at h
  | i :: rest, k + 1, hk, tgt, h => by
    have ih := cfgTargets_mem_jump rest k (by simp at hk; omega) tgt h
    cases i <;> simp only [cfgTargets, List.contains_cons, Bool.or_eq_true, ih, or_true]

private theorem cfgTargets_mem_branch {r : Nat} :
    ∀ (code : List (RAMInstr r)) (k : Nat) (hk : k < code.length) (cnd : RAMCond r) (tgt : Nat),
      code[k]'hk = .branch cnd tgt → (cfgTargets code).contains tgt = true
  | [], _, hk, _, _, _ => by simp at hk
  | .branch _ t :: _, 0, _, _, tgt, h => by
    simp only [List.getElem_cons_zero, RAMInstr.branch.injEq] at h; rcases h with ⟨_, rfl⟩; simp [cfgTargets]
  | .jump _ :: _, 0, _, _, _, h => by simp at h
  | .const _ _ :: _, 0, _, _, _, h => by simp at h
  | .copy _ _ :: _, 0, _, _, _, h => by simp at h
  | .bin _ _ _ _ :: _, 0, _, _, _, h => by simp at h
  | .load _ _ :: _, 0, _, _, _, h => by simp at h
  | .store _ _ :: _, 0, _, _, _, h => by simp at h
  | .rand _ _ :: _, 0, _, _, _, h => by simp at h
  | .query _ _ _ _ :: _, 0, _, _, _, h => by simp at h
  | .macro _ _ _ _ _ :: _, 0, _, _, _, h => by simp at h
  | .halt _ _ :: _, 0, _, _, _, h => by simp at h
  | i :: rest, k + 1, hk, cnd, tgt, h => by
    have ih := cfgTargets_mem_branch rest k (by simp at hk; omega) cnd tgt h
    cases i <;> simp only [cfgTargets, List.contains_cons, Bool.or_eq_true, ih, or_true]

@[expose] def cfgValSat {r : Nat} (S : CfgSpec r) (w fVal rVal dVal : Nat) (c : RAMCfg r)
    (v : CfgVal) (val : Nat) : Prop :=
  match v with
  | .top => True
  | .k n => val = n
  | .fOff d => -(S.minNeg : Int) ≤ d ∧ (val : Int) = (fVal : Int) + d
  | .hOff d => S.useH = true ∧ val = c.data.regs S.hReg + d
  | .rOff d => val = rVal + d
  | .wVal => S.useP = true ∧ val = w
  | .dOff d => S.useP = true ∧ val = dVal + d
  | .pOff d => S.useP = true ∧ val = c.data.regs S.pReg + d
  | .divW => S.useP = true ∧ val = c.data.regs S.pReg / w
  | .sOff d => S.useP = true ∧ val = dVal + c.data.regs S.pReg / w + d

/-- Entry/exit invariant certified by `cfgCheck_mono`. -/
@[expose] def CfgInv {r : Nat} (S : CfgSpec r) (w fVal hMin hBase rVal dVal pBase t0 : Nat)
    (KeepMem : Nat → Prop) (m_ref : Nat → Nat) (c : RAMCfg r) : Prop :=
  t0 ≤ c.time ∧
  c.data.regs S.fReg = fVal ∧
  (S.useH = true → hMin ≤ c.data.regs S.hReg ∧
    c.data.regs S.hReg ≤ hBase + S.initHSlack + S.rateH * (c.time - t0)) ∧
  (S.useP = true → c.data.regs S.wReg = w ∧ c.data.regs S.dReg = dVal ∧
    c.data.regs S.pReg ≤ pBase + S.rateP * (c.time - t0)) ∧
  (∀ rr, S.rReg = some rr → c.data.regs rr = rVal) ∧
  (∀ rs, S.resSlot = some rs → ∀ a : Nat, (a : Int) = (fVal : Int) + rs → c.data.mem a = rVal) ∧
  (∀ z, KeepMem z → c.data.mem z = m_ref z)

private def cfgStSat {r : Nat} (S : CfgSpec r) (w fVal hMin hBase rVal dVal pBase t0 : Nat)
    (KeepMem : Nat → Prop) (m_ref : Nat → Nat) (c : RAMCfg r) (st : CfgSt r) : Prop :=
  t0 ≤ c.time ∧
  st.hSlack ≤ S.maxHSlack ∧
  c.data.regs S.fReg = fVal ∧
  (S.useH = true → hMin ≤ c.data.regs S.hReg ∧
    c.data.regs S.hReg ≤ hBase + st.hSlack + S.rateH * (c.time - t0)) ∧
  (S.useP = true → c.data.regs S.wReg = w ∧ c.data.regs S.dReg = dVal ∧
    c.data.regs S.pReg ≤ pBase + S.rateP * (c.time - t0)) ∧
  (∀ rr, S.rReg = some rr → c.data.regs rr = rVal) ∧
  (∀ rs, S.resSlot = some rs → ∀ a : Nat, (a : Int) = (fVal : Int) + rs → c.data.mem a = rVal) ∧
  (∀ z, KeepMem z → c.data.mem z = m_ref z) ∧
  (∀ i : Fin r, cfgValSat S w fVal rVal dVal c (st.regs i) (c.data.regs i))

private theorem cfgStSat_init {r : Nat} (S : CfgSpec r) {w fVal hMin hBase rVal dVal pBase t0 : Nat}
    {KeepMem : Nat → Prop} {m_ref : Nat → Nat} {c : RAMCfg r}
    (him : S.initHSlack ≤ S.maxHSlack)
    (hI : CfgInv S w fVal hMin hBase rVal dVal pBase t0 KeepMem m_ref c) :
    cfgStSat S w fVal hMin hBase rVal dVal pBase t0 KeepMem m_ref c (cfgInit S) := by
  obtain ⟨ht, hf, hh, hp, hrr, hres, hkm⟩ := hI
  refine ⟨ht, him, hf, hh, hp, hrr, hres, hkm, fun i => ?_⟩
  unfold cfgInit; dsimp only
  split_ifs with h1 h2 h3 h4 h5 h6
  · simp only [beq_iff_eq] at h1; subst h1; exact ⟨by omega, by simp [hf]⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h2; rcases h2 with ⟨huH, rfl⟩; exact ⟨huH, by simp⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h3; rcases h3 with ⟨huP, rfl⟩; exact ⟨huP, (hp huP).1⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h4; rcases h4 with ⟨huP, rfl⟩; exact ⟨huP, by simp [(hp huP).2.1]⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h5; rcases h5 with ⟨huP, rfl⟩; exact ⟨huP, by simp⟩
  · simp only [beq_iff_eq] at h6; simp [cfgValSat, hrr i h6]
  · trivial

private theorem cfgStSat_toInv {r : Nat} (S : CfgSpec r) {w fVal hMin hBase rVal dVal pBase t0 : Nat}
    {KeepMem : Nat → Prop} {m_ref : Nat → Nat} {c : RAMCfg r} {st : CfgSt r}
    (hs : cfgStSat S w fVal hMin hBase rVal dVal pBase t0 KeepMem m_ref c st)
    (hsl : st.hSlack ≤ S.initHSlack) :
    CfgInv S w fVal hMin hBase rVal dVal pBase t0 KeepMem m_ref c :=
  let ⟨ht, _, hf, hh, hp, hrr, hres, hkm, _⟩ := hs
  ⟨ht, hf, fun huH => ⟨(hh huH).1, Nat.le_trans (hh huH).2 (by omega)⟩, hp, hrr, hres, hkm⟩

private theorem cfgValSat_evalBin {r : Nat} (S : CfgSpec r) {w fVal rVal dVal : Nat}
    {c : RAMCfg r} (op : RAMBinOp) {va vb : CfgVal} {a b : Nat}
    (hfMin : S.minNeg ≤ fVal)
    (ha : cfgValSat S w fVal rVal dVal c va a) (hb : cfgValSat S w fVal rVal dVal c vb b) :
    cfgValSat S w fVal rVal dVal c (cfgEvalBin S.minNeg op va vb) (op.eval a b) := by
  cases op <;> cases va <;> cases vb <;>
    simp only [cfgEvalBin, cfgValSat, RAMBinOp.eval] at ha hb ⊢ <;>
    try trivial
  all_goals first
    | omega
    | (subst ha; subst hb; rfl)
    | exact ⟨ha.1, by omega⟩
    | exact ⟨hb.1, by omega⟩
    | (split_ifs with h <;> dsimp only <;> first | trivial | omega | exact ⟨ha.1, by omega⟩)
    | (rename_i d; cases d with | zero => exact ⟨ha.1, by rw [ha.2, hb.2]; simp⟩ | succ _ => trivial)

private theorem cfgValSat_congr_reg {r : Nat} (S : CfgSpec r) {w fVal rVal dVal : Nat}
    {c c1 : RAMCfg r} {v : CfgVal} {val : Nat}
    (h : cfgValSat S w fVal rVal dVal c v val)
    (hh : S.useH = true → c1.data.regs S.hReg = c.data.regs S.hReg)
    (hp : S.useP = true → c1.data.regs S.pReg = c.data.regs S.pReg) :
    cfgValSat S w fVal rVal dVal c1 v val := by
  cases v <;> simp only [cfgValSat] at h ⊢
  all_goals first
    | exact h
    | exact ⟨h.1, by rw [hh h.1]; exact h.2⟩
    | exact ⟨h.1, by rw [hp h.1]; exact h.2⟩

private theorem cfgStepAssign_sound {r : Nat} (S : CfgSpec r)
    {w fVal hMin hBase rVal dVal pBase t0 : Nat} {KeepMem : Nat → Prop} {m_ref : Nat → Nat}
    {c c1 : RAMCfg r} {st nst : CfgSt r} {d : Fin r} {v : CfgVal} {val : Nat}
    (hHP : S.useH = true → S.useP = true → S.hReg ≠ S.pReg)
    (hsat : cfgStSat S w fVal hMin hBase rVal dVal pBase t0 KeepMem m_ref c st)
    (hstep : cfgStepAssign S st d v = some nst)
    (hval : cfgValSat S w fVal rVal dVal c v val)
    (ht1 : c1.time = c.time + 1) (hm1 : c1.data.mem = c.data.mem)
    (hrd : c1.data.regs d = val) (hro : ∀ i, i ≠ d → c1.data.regs i = c.data.regs i) :
    cfgStSat S w fVal hMin hBase rVal dVal pBase t0 KeepMem m_ref c1 nst ∧
    (∀ i, S.keep i = true → c1.data.regs i = c.data.regs i) ∧
    (S.useH = true → c.data.regs S.hReg ≤ c1.data.regs S.hReg) ∧
    (S.useP = true → c.data.regs S.pReg ≤ c1.data.regs S.pReg) := by
  obtain ⟨ht0, hslMax, hf, hh, hp, hrr, hres, hkm, hregs⟩ := hsat
  unfold cfgStepAssign at hstep
  by_cases hcan : cfgCanWriteReg S d = true
  swap
  · simp [hcan] at hstep
  simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
  simp only [cfgCanWriteReg, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, Bool.or_eq_true] at hcan
  obtain ⟨⟨⟨hkd, hdf⟩, hwd⟩, hdrr⟩ := hcan
  have hkeep : ∀ i, S.keep i = true → c1.data.regs i = c.data.regs i := fun i hi =>
    hro i (fun e => by subst e; rw [hi] at hkd; cases hkd)
  have hf1 : c1.data.regs S.fReg = fVal := (hro S.fReg hdf.symm).trans hf
  have hrr1 : ∀ rr, S.rReg = some rr → c1.data.regs rr = rVal := fun rr heq =>
    (hro rr (fun e => by subst e; exact hdrr heq)).trans (hrr rr heq)
  have hres1 : ∀ rs, S.resSlot = some rs → ∀ a : Nat, (a : Int) = (fVal : Int) + rs → c1.data.mem a = rVal :=
    fun rs hrs a ha => by rw [hm1]; exact hres rs hrs a ha
  have hkm1 : ∀ z, KeepMem z → c1.data.mem z = m_ref z := fun z hz => by rw [hm1]; exact hkm z hz
  by_cases hdh : (S.useH && d == S.hReg) = true
  · simp only [hdh, ↓reduceIte] at hstep
    simp only [Bool.and_eq_true, beq_iff_eq] at hdh; obtain ⟨huH, rfl⟩ := hdh
    cases v with
    | hOff dh =>
      dsimp only at hstep
      by_cases hok : (decide (dh ≤ S.maxH) && decide (st.hSlack + dh - S.rateH ≤ S.maxHSlack)) = true
      swap
      · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
      simp only [hok, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hh_eq : c1.data.regs S.hReg = c.data.regs S.hReg + dh := by rw [hrd]; exact hval.2
      have hh1 : hMin ≤ c1.data.regs S.hReg ∧
          c1.data.regs S.hReg ≤ hBase + (st.hSlack + dh - S.rateH) + S.rateH * (c1.time - t0) := by
        have ⟨h1, h2⟩ := hh huH
        rw [hh_eq, ht1, show c.time + 1 - t0 = (c.time - t0) + 1 by omega, Nat.mul_add, Nat.mul_one]
        exact ⟨by omega, by omega⟩
      have hp_eq : S.useP = true → c1.data.regs S.pReg = c.data.regs S.pReg := fun huP =>
        hro S.pReg (hHP huH huP).symm
      have hp1 : S.useP = true → c1.data.regs S.wReg = w ∧ c1.data.regs S.dReg = dVal ∧
          c1.data.regs S.pReg ≤ pBase + S.rateP * (c1.time - t0) := fun huP => by
        have hwd' : S.hReg ≠ S.wReg ∧ S.hReg ≠ S.dReg := hwd.resolve_left (by simp [huP])
        have hpe := hp_eq huP; have := (hp huP).2.2
        rw [ht1, show c.time + 1 - t0 = (c.time - t0) + 1 by omega, Nat.mul_add]
        exact ⟨(hro S.wReg hwd'.1.symm).trans (hp huP).1,
          (hro S.dReg hwd'.2.symm).trans (hp huP).2.1, by omega⟩
      refine ⟨⟨by omega, hok.2, hf1, fun _ => hh1, hp1, hrr1, hres1, hkm1, fun i => ?_⟩,
        hkeep, fun _ => by omega, fun huP => by rw [hp_eq huP]⟩
      simp only [cfgClearH]
      split_ifs with hi
      · simp only [beq_iff_eq] at hi; subst hi; exact ⟨huH, by simp⟩
      · simp only [beq_iff_eq] at hi
        have hri := hregs i; rw [← hro i hi] at hri
        cases hvi : st.regs i <;> rw [hvi] at hri <;> simp only [cfgValSat] at hri ⊢
        all_goals first | trivial | exact hri | exact ⟨hri.1, by rw [hp_eq hri.1]; exact hri.2⟩
    | top | k _ | fOff _ | rOff _ | wVal | dOff _ | pOff _ | divW | sOff _ => cases hstep
  · simp only [hdh, Bool.false_eq_true, ↓reduceIte] at hstep
    have hneH : S.useH = true → d ≠ S.hReg := fun huH e => by subst e; simp [huH] at hdh
    by_cases hdp : (S.useP && d == S.pReg) = true
    · simp only [hdp, ↓reduceIte] at hstep
      simp only [Bool.and_eq_true, beq_iff_eq] at hdp; obtain ⟨huP, rfl⟩ := hdp
      cases v with
      | pOff dp =>
        dsimp only at hstep
        by_cases hok : dp ≤ S.rateP
        swap
        · simp only [hok, ↓reduceIte] at hstep; cases hstep
        simp only [hok, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
        have hp_eq : c1.data.regs S.pReg = c.data.regs S.pReg + dp := by rw [hrd]; exact hval.2
        have hh_eq : S.useH = true → c1.data.regs S.hReg = c.data.regs S.hReg := fun huH =>
          hro S.hReg (hneH huH).symm
        have hh1 : S.useH = true → hMin ≤ c1.data.regs S.hReg ∧
            c1.data.regs S.hReg ≤ hBase + (st.hSlack - S.rateH) + S.rateH * (c1.time - t0) := fun huH => by
          have ⟨h1, h2⟩ := hh huH; rw [hh_eq huH, ht1, show c.time + 1 - t0 = (c.time - t0) + 1 by omega, Nat.mul_add, Nat.mul_one]
          exact ⟨h1, by omega⟩
        have hp1 : S.useP = true → c1.data.regs S.wReg = w ∧ c1.data.regs S.dReg = dVal ∧
            c1.data.regs S.pReg ≤ pBase + S.rateP * (c1.time - t0) := fun _ => by
          have hwd' : S.pReg ≠ S.wReg ∧ S.pReg ≠ S.dReg := hwd.resolve_left (by simp [huP])
          have := (hp huP).2.2
          rw [hp_eq, ht1, show c.time + 1 - t0 = (c.time - t0) + 1 by omega, Nat.mul_add, Nat.mul_one]
          exact ⟨(hro S.wReg hwd'.1.symm).trans (hp huP).1,
            (hro S.dReg hwd'.2.symm).trans (hp huP).2.1, by omega⟩
        refine ⟨⟨by omega, by dsimp only; omega, hf1, hh1, hp1, hrr1, hres1, hkm1, fun i => ?_⟩,
          hkeep, fun huH => by rw [hh_eq huH], fun _ => by omega⟩
        simp only [cfgClearP]
        split_ifs with hi
        · simp only [beq_iff_eq] at hi; subst hi; exact ⟨huP, by simp⟩
        · simp only [beq_iff_eq] at hi
          have hri := hregs i; rw [← hro i hi] at hri
          cases hvi : st.regs i <;> rw [hvi] at hri <;> simp only [cfgValSat] at hri ⊢
          all_goals first | trivial | exact hri | exact ⟨hri.1, by rw [hh_eq hri.1]; exact hri.2⟩
      | top | k _ | fOff _ | hOff _ | rOff _ | wVal | dOff _ | divW | sOff _ => cases hstep
    · simp only [hdp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
      have hneP : S.useP = true → d ≠ S.pReg := fun huP e => by subst e; simp [huP] at hdp
      have hh_eq : S.useH = true → c1.data.regs S.hReg = c.data.regs S.hReg := fun huH => hro S.hReg (hneH huH).symm
      have hp_eq : S.useP = true → c1.data.regs S.pReg = c.data.regs S.pReg := fun huP => hro S.pReg (hneP huP).symm
      have hh1 : S.useH = true → hMin ≤ c1.data.regs S.hReg ∧
          c1.data.regs S.hReg ≤ hBase + (st.hSlack - S.rateH) + S.rateH * (c1.time - t0) := fun huH => by
        have ⟨h1, h2⟩ := hh huH; rw [hh_eq huH, ht1, show c.time + 1 - t0 = (c.time - t0) + 1 by omega, Nat.mul_add, Nat.mul_one]
        exact ⟨h1, by omega⟩
      have hp1 : S.useP = true → c1.data.regs S.wReg = w ∧ c1.data.regs S.dReg = dVal ∧
          c1.data.regs S.pReg ≤ pBase + S.rateP * (c1.time - t0) := fun huP => by
        have hwd' : d ≠ S.wReg ∧ d ≠ S.dReg := hwd.resolve_left (by simp [huP])
        have := (hp huP).2.2
        rw [hp_eq huP, ht1, show c.time + 1 - t0 = (c.time - t0) + 1 by omega, Nat.mul_add]
        exact ⟨(hro S.wReg hwd'.1.symm).trans (hp huP).1,
          (hro S.dReg hwd'.2.symm).trans (hp huP).2.1, by omega⟩
      refine ⟨⟨by omega, by dsimp only; omega, hf1, hh1, hp1, hrr1, hres1, hkm1, fun i => ?_⟩,
        hkeep, fun huH => by rw [hh_eq huH], fun huP => by rw [hp_eq huP]⟩
      simp only [cfgSet]
      split_ifs with hi
      · simp only [beq_iff_eq] at hi; subst hi
        rw [hrd]; exact cfgValSat_congr_reg S hval hh_eq hp_eq
      · simp only [beq_iff_eq] at hi
        rw [hro i hi]; exact cfgValSat_congr_reg S (hregs i) hh_eq hp_eq

/-- **Main Soundness Theorem (`cfgCheck_mono`)**: any shift-normalized CFG block passing
`cfgCheck S code0 = true` preserves `CfgInv`, `keep` registers, `KeepMem`, and monotonicity of
`time`, `hReg`, `pReg`, and ceiling `B`, while touching only addresses `< B c'`. -/
theorem cfgCheck_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : Nat} {M : RAMMacros} {p : RAMProgram r} {o len : Nat}
    (S : CfgSpec r) (code0 : List (RAMInstr r))
    (fVal hMin hBase rVal dVal pBase t0 : Nat)
    (KeepMem : Nat → Prop) (m_ref : Nat → Nat) (B : RAMCfg r → Nat)
    (hb : BlockAt p o (shiftCode o code0)) (hlen : code0.length = len)
    (hchk : cfgCheck S code0 = true)
    (hfMin : S.minNeg ≤ fVal)
    (hB_mono : ∀ c c', c.time ≤ c'.time → B c ≤ B c')
    (hres_keep : ∀ rs, S.resSlot = some rs → ∀ a : Nat, (a : Int) = (fVal : Int) + rs → KeepMem a)
    (hkeepF : ∀ off : Int, S.allowFWr off = true → -(S.minNeg : Int) ≤ off →
      ∀ a : Nat, (a : Int) = (fVal : Int) + off → ¬ KeepMem a)
    (hkeepH : S.useH = true → ∀ z, hMin ≤ z → ¬ KeepMem z)
    (hkeepR : ∀ off, off ≤ S.maxR → ¬ KeepMem (rVal + off))
    (hkeepS : S.useP = true → ∀ z, dVal ≤ z → ¬ KeepMem z)
    (hFB : ∀ off : Int, (S.allowFRd off = true ∨ S.allowFWr off = true) → -(S.minNeg : Int) ≤ off →
      ∀ a : Nat, (a : Int) = (fVal : Int) + off → ∀ c, t0 ≤ c.time → a < B c)
    (hHB : S.useH = true → ∀ c, t0 ≤ c.time →
      hBase + S.maxHSlack + S.rateH * (c.time - t0) + S.maxH < B c)
    (hRB : ∀ c, t0 ≤ c.time → rVal + S.maxR < B c)
    (hSB : S.useP = true → ∀ c, t0 ≤ c.time →
      dVal + (pBase + S.rateP * (c.time - t0)) / w + S.maxS < B c) :
    MonoPT (spec := spec) w M p o len
      (CfgInv S w fVal hMin hBase rVal dVal pBase t0 KeepMem m_ref)
      (fun c c' =>
        CfgInv S w fVal hMin hBase rVal dVal pBase t0 KeepMem m_ref c' ∧
        c.time ≤ c'.time ∧
        (∀ i, S.keep i = true → c'.data.regs i = c.data.regs i) ∧
        (S.useH = true → c.data.regs S.hReg ≤ c'.data.regs S.hReg) ∧
        (S.useP = true → c.data.regs S.pReg ≤ c'.data.regs S.pReg) ∧
        B c ≤ B c')
      B := by
  subst hlen
  simp only [cfgCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne,
    decide_eq_true_eq] at hchk
  obtain ⟨⟨hHP_raw, him⟩, haux⟩ := hchk
  have hHP : S.useH = true → S.useP = true → S.hReg ≠ S.pReg := fun h1 h2 => by
    rcases hHP_raw with (h | h) | h
    · rw [h1] at h; cases h
    · rw [h2] at h; cases h
    · exact h
  let tgts := cfgTargets code0
  let stOf (k : Nat) := cfgStAt S code0.length tgts 0 (cfgInit S) code0 k
  suffices hmain : ∀ (T : Nat) (c : RAMCfg r), o ≤ c.pc → c.pc ≤ o + code0.length →
      (c.pc = o + code0.length → CfgInv S w fVal hMin hBase rVal dVal pBase t0 KeepMem m_ref c) →
      (∀ hk : c.pc - o < code0.length,
        cfgStSat S w fVal hMin hBase rVal dVal pBase t0 KeepMem m_ref c (stOf (c.pc - o))) →
      ∀ c', some c' ∈ support (runIn (spec := spec) w M p o (o + code0.length) T c) →
      c'.pc = o + code0.length ∧
      CfgInv S w fVal hMin hBase rVal dVal pBase t0 KeepMem m_ref c' ∧
      c.time ≤ c'.time ∧
      (∀ i, S.keep i = true → c'.data.regs i = c.data.regs i) ∧
      (S.useH = true → c.data.regs S.hReg ≤ c'.data.regs S.hReg) ∧
      (S.useP = true → c.data.regs S.pReg ≤ c'.data.regs S.pReg) ∧
      B c ≤ B c' ∧ TouchedBelow (B c') c c' by
    intro T c c' hpc hI hc'
    obtain ⟨hpc', hIf, ht', hkr, hh', hp', hB', htb⟩ :=
      hmain T c (by omega) (by omega) (fun _ => hI)
        (fun hk => by
          rw [show c.pc - o = 0 by omega]
          cases code0 with
          | nil => exact absurd hk (by simp)
          | cons i rest =>
            show cfgStSat _ _ _ _ _ _ _ _ _ _ _ c (if tgts.contains 0 then cfgInit S else cfgInit S)
            split_ifs <;> exact cfgStSat_init S him hI)
        c' hc'
    exact ⟨hpc', ⟨hIf, ht', hkr, hh', hp', hB'⟩, htb⟩
  intro T c hlo hhi hEnd hsat
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro c' hc'
    by_cases hR : InR o (o + code0.length) c.pc
    · have hk : c.pc - o < code0.length := by simp only [InR] at hR; omega
      have hpc_eq : o + (c.pc - o) = c.pc := by simp only [InR] at hR; omega
      have hi : p[c.pc]? = some (shiftInstr o (code0[c.pc - o]'hk)) := by
        have h0 := hb (c.pc - o) (by simpa [shiftCode_length] using hk)
        rw [hpc_eq] at h0
        rw [h0, List.getElem?_eq_getElem (by simpa [shiftCode_length] using hk), shiftCode_getElem]
      obtain ⟨nst, hstep, hEndSl, hNext, _⟩ :=
        cfgAux_step S code0.length tgts 0 (cfgInit S) code0 haux (c.pc - o) hk
      have hsat_cur := hsat hk
      let Goal : Prop :=
        c'.pc = o + code0.length ∧
        CfgInv S w fVal hMin hBase rVal dVal pBase t0 KeepMem m_ref c' ∧
        c.time ≤ c'.time ∧
        (∀ i, S.keep i = true → c'.data.regs i = c.data.regs i) ∧
        (S.useH = true → c.data.regs S.hReg ≤ c'.data.regs S.hReg) ∧
        (S.useP = true → c.data.regs S.pReg ≤ c'.data.regs S.pReg) ∧
        B c ≤ B c' ∧ TouchedBelow (B c') c c'
      -- Helper to close any single step to pc1 = c.pc + 1 with next cfgStSat nst
      have finishStep : ∀ (c1 : RAMCfg r),
          c1.pc = c.pc + 1 → c1.time = c.time + 1 →
          cfgStSat S w fVal hMin hBase rVal dVal pBase t0 KeepMem m_ref c1 nst →
          (∀ i, S.keep i = true → c1.data.regs i = c.data.regs i) →
          (S.useH = true → c.data.regs S.hReg ≤ c1.data.regs S.hReg) →
          (S.useP = true → c.data.regs S.pReg ≤ c1.data.regs S.pReg) →
          (∀ (B1 : Nat), B c1 ≤ B1 → TouchedBelow B1 c c1) →
          some c' ∈ support (runIn (spec := spec) w M p o (o + code0.length) T c1) →
          c.time < T → Goal := by
        intro c1 hpc1 ht1 hsat1 hkr1 hh1 hp1 htb1 hrun hT
        have hEnd1 : c1.pc = o + code0.length → CfgInv S w fVal hMin hBase rVal dVal pBase t0 KeepMem m_ref c1 :=
          fun he => cfgStSat_toInv S hsat1 (hEndSl (by omega))
        have hsat1' : ∀ hk1 : c1.pc - o < code0.length,
            cfgStSat S w fVal hMin hBase rVal dVal pBase t0 KeepMem m_ref c1 (stOf (c1.pc - o)) := by
          intro hk1
          have hsub : c1.pc - o = c.pc - o + 1 := by omega
          have hN := hNext (hsub ▸ hk1)
          dsimp only [stOf]; rw [hsub]
          split_ifs at hN with htgt
          · rw [hN.2]; exact cfgStSat_init S him (cfgStSat_toInv S hsat1 hN.1)
          · rw [hN]; exact hsat1
        obtain ⟨hpc', hIf, ht', hkr', hh', hp', hB', htb'⟩ :=
          ih (T - c1.time) (by omega) c1 (by omega) (by omega) hEnd1 hsat1' rfl c' hrun
        exact ⟨hpc', hIf, by omega, fun i ki => (hkr' i ki).trans (hkr1 i ki),
          fun huH => Nat.le_trans (hh1 huH) (hh' huH),
          fun huP => Nat.le_trans (hp1 huP) (hp' huP),
          Nat.le_trans (hB_mono c c1 (by omega)) hB', (htb1 (B c') hB').trans htb'⟩
      set instr := code0[c.pc - o]'hk
      cases hinstr : instr with
      | jump tgt =>
        simp only [hinstr, cfgStep] at hstep
        by_cases hok : (decide (tgt ≤ code0.length) && decide ((stOf (c.pc - o)).hSlack - S.rateH ≤ S.initHSlack)) = true
        swap
        · dsimp only [stOf] at hok; simp only [hok, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        have hi' : p[c.pc]? = some (.jump (o + tgt)) := by simpa [hinstr, shiftInstr] using hi
        obtain ⟨hT, -, hrun⟩ := runIn_jump_inv hR hi' hc'
        have hI1 : CfgInv S w fVal hMin hBase rVal dVal pBase t0 KeepMem m_ref (goto c (o + tgt)) := by
          obtain ⟨ht0, _, hf, hh, hp, hrr, hres, hkm, _⟩ := hsat_cur
          refine ⟨by simp [goto]; omega, hf, fun huH => ?_, fun huP => ?_, hrr, hres, hkm⟩
          · have ⟨h1, h2⟩ := hh huH
            simp only [goto]
            rw [show c.time + 1 - t0 = (c.time - t0) + 1 by omega, Nat.mul_add, Nat.mul_one]
            exact ⟨h1, by omega⟩
          · have ⟨h1, h2, h3⟩ := hp huP
            simp only [goto]
            rw [show c.time + 1 - t0 = (c.time - t0) + 1 by omega, Nat.mul_add]
            exact ⟨h1, h2, by omega⟩
        have htgt_in : tgts.contains tgt = true := cfgTargets_mem_jump code0 (c.pc - o) hk tgt hinstr
        have hsat1 : ∀ hk1 : (goto c (o + tgt)).pc - o < code0.length,
            cfgStSat S w fVal hMin hBase rVal dVal pBase t0 KeepMem m_ref (goto c (o + tgt))
              (stOf ((goto c (o + tgt)).pc - o)) := by
          intro hk1
          have hsub : (goto c (o + tgt)).pc - o = tgt := by simp [goto]
          obtain ⟨_, _, _, _, hreset⟩ := cfgAux_step S code0.length tgts 0 (cfgInit S) code0 haux tgt (hsub ▸ hk1)
          dsimp only [stOf]; rw [hsub, hreset (by simpa using htgt_in)]
          exact cfgStSat_init S him hI1
        obtain ⟨hpc', hIf, ht', hkr', hh', hp', hB', htb'⟩ :=
          ih (T - (c.time + 1)) (by omega) (goto c (o + tgt)) (by simp [goto]) (by simp [goto]; omega)
            (fun _ => hI1) hsat1 rfl c' hrun
        exact ⟨hpc', hIf, by simp [goto] at ht'; omega, hkr', hh', hp',
          Nat.le_trans (hB_mono c _ (by simp [goto])) hB', TouchedBelow.goto_left.1 htb'⟩
      | branch cnd tgt =>
        simp only [hinstr, cfgStep] at hstep
        by_cases hok : (decide (tgt ≤ code0.length) && decide ((stOf (c.pc - o)).hSlack - S.rateH ≤ S.initHSlack)) = true
        swap
        · dsimp only [stOf] at hok; simp only [hok, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
        have hok' : (decide (tgt ≤ code0.length) &&
            decide ((cfgStAt S code0.length tgts 0 (cfgInit S) code0 (c.pc - o)).hSlack - S.rateH ≤ S.initHSlack)) = true := hok
        simp only [hok', ↓reduceIte, Option.some.injEq] at hstep
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        have hi' : p[c.pc]? = some (.branch cnd (o + tgt)) := by simpa [hinstr, shiftInstr] using hi
        obtain ⟨hT, -, hrun⟩ := runIn_branch_inv hR hi' hc'
        set pc1 := if condHolds c cnd then o + tgt else c.pc + 1
        have hI1 : CfgInv S w fVal hMin hBase rVal dVal pBase t0 KeepMem m_ref (goto c pc1) := by
          obtain ⟨ht0, _, hf, hh, hp, hrr, hres, hkm, _⟩ := hsat_cur
          refine ⟨by simp [goto]; omega, hf, fun huH => ?_, fun huP => ?_, hrr, hres, hkm⟩
          · have ⟨h1, h2⟩ := hh huH
            simp only [goto]
            rw [show c.time + 1 - t0 = (c.time - t0) + 1 by omega, Nat.mul_add, Nat.mul_one]
            exact ⟨h1, by omega⟩
          · have ⟨h1, h2, h3⟩ := hp huP
            simp only [goto]
            rw [show c.time + 1 - t0 = (c.time - t0) + 1 by omega, Nat.mul_add]
            exact ⟨h1, h2, by omega⟩
        have hpc1_b : o ≤ pc1 ∧ pc1 ≤ o + code0.length := by dsimp only [pc1]; split_ifs <;> omega
        have hsat1 : ∀ hk1 : (goto c pc1).pc - o < code0.length,
            cfgStSat S w fVal hMin hBase rVal dVal pBase t0 KeepMem m_ref (goto c pc1)
              (stOf ((goto c pc1).pc - o)) := by
          intro hk1
          by_cases hcond : condHolds c cnd = true
          · have hsub : (goto c pc1).pc - o = tgt := by simp [goto, pc1, hcond]
            have htgt_in : tgts.contains tgt = true := cfgTargets_mem_branch code0 (c.pc - o) hk cnd tgt hinstr
            obtain ⟨_, _, _, _, hreset⟩ := cfgAux_step S code0.length tgts 0 (cfgInit S) code0 haux tgt (hsub ▸ hk1)
            dsimp only [stOf]; rw [hsub, hreset (by simpa using htgt_in)]
            exact cfgStSat_init S him hI1
          · have hsub : (goto c pc1).pc - o = c.pc - o + 1 := by simp [goto, pc1, hcond]; omega
            have hN := hNext (hsub ▸ hk1)
            dsimp only [stOf]; rw [hsub]
            split_ifs at hN with htgt
            · rw [hN.2]; exact cfgStSat_init S him hI1
            · rw [hN, ← hstep]; exact cfgStSat_init S him hI1
        obtain ⟨hpc', hIf, ht', hkr', hh', hp', hB', htb'⟩ :=
          ih (T - (c.time + 1)) (by omega) (goto c pc1) hpc1_b.1 hpc1_b.2
            (fun _ => hI1) hsat1 rfl c' hrun
        exact ⟨hpc', hIf, by simp [goto] at ht'; omega, hkr', hh', hp',
          Nat.le_trans (hB_mono c _ (by simp [goto])) hB', TouchedBelow.goto_left.1 htb'⟩
      | const d v =>
        simp only [hinstr, cfgStep] at hstep
        have hi' : p[c.pc]? = some (.const d v) := by simpa [hinstr, shiftInstr] using hi
        obtain ⟨hT, -, hrun⟩ := runIn_simple_step_inv hR hi' rfl hc'
        obtain ⟨hsat1, hkr1, hh1, hp1⟩ := cfgStepAssign_sound S (c1 := exec (.const d v) c) hHP hsat_cur hstep rfl
          rfl rfl (by simp [exec, RAMData.set]) (fun i hi => by simp [exec, RAMData.set, hi])
        exact finishStep (exec (.const d v) c) rfl rfl hsat1 hkr1 hh1 hp1
          (fun _ _ => TouchedBelow.of_eq rfl) hrun hT
      | copy d s =>
        simp only [hinstr, cfgStep] at hstep
        have hi' : p[c.pc]? = some (.copy d s) := by simpa [hinstr, shiftInstr] using hi
        obtain ⟨hT, -, hrun⟩ := runIn_simple_step_inv hR hi' rfl hc'
        obtain ⟨hsat1, hkr1, hh1, hp1⟩ := cfgStepAssign_sound S (c1 := exec (.copy d s) c) hHP hsat_cur hstep (hsat_cur.2.2.2.2.2.2.2.2 s)
          rfl rfl (by simp [exec, RAMData.set]) (fun i hi => by simp [exec, RAMData.set, hi])
        exact finishStep (exec (.copy d s) c) rfl rfl hsat1 hkr1 hh1 hp1
          (fun _ _ => TouchedBelow.of_eq rfl) hrun hT
      | bin op d a b =>
        simp only [hinstr, cfgStep] at hstep
        have hi' : p[c.pc]? = some (.bin op d a b) := by simpa [hinstr, shiftInstr] using hi
        obtain ⟨hT, -, hrun⟩ := runIn_simple_step_inv hR hi' rfl hc'
        have hv := cfgValSat_evalBin S op hfMin (hsat_cur.2.2.2.2.2.2.2.2 a) (hsat_cur.2.2.2.2.2.2.2.2 b)
        obtain ⟨hsat1, hkr1, hh1, hp1⟩ := cfgStepAssign_sound S (c1 := exec (.bin op d a b) c) hHP hsat_cur hstep hv
          rfl rfl (by simp [exec, RAMData.set]) (fun i hi => by simp [exec, RAMData.set, hi])
        exact finishStep (exec (.bin op d a b) c) rfl rfl hsat1 hkr1 hh1 hp1
          (fun _ _ => TouchedBelow.of_eq rfl) hrun hT
      | load d a =>
        simp only [hinstr, cfgStep] at hstep
        by_cases hbad : (!cfgCanWriteReg S d || (S.useH && d == S.hReg) || (S.useP && d == S.pReg)) = true
        · simp only [hbad, ↓reduceIte] at hstep; cases hstep
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hstep
        simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq, not_or, not_and] at hbad
        obtain ⟨⟨hcan_f, hneH⟩, hneP⟩ := hbad
        have hcan : cfgCanWriteReg S d = true := by cases hc : cfgCanWriteReg S d <;> simp [hc] at hcan_f ⊢
        have hi' : p[c.pc]? = some (.load d a) := by simpa [hinstr, shiftInstr] using hi
        obtain ⟨hT, -, hrun⟩ := runIn_simple_step_inv hR hi' rfl hc'
        have hloadStep : ∀ (rv : CfgVal) (hrv : cfgValSat S w fVal rVal dVal c rv (c.data.mem (c.data.regs a)))
            (haB : c.data.regs a < B (exec (.load d a) c)),
            nst = { regs := cfgSet (stOf (c.pc - o)).regs d rv, hSlack := (stOf (c.pc - o)).hSlack - S.rateH } →
            Goal := by
          intro rv hrv haB hnst
          have hstepA : cfgStepAssign S (stOf (c.pc - o)) d rv = some nst := by
            unfold cfgStepAssign
            simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h1 : (S.useH && d == S.hReg) = false := by
              cases h : S.useH <;> simp; intro he; exact hneH h he
            have h2 : (S.useP && d == S.pReg) = false := by
              cases h : S.useP <;> simp; intro he; exact hneP h he
            simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, hnst]
          obtain ⟨hsat1, hkr1, hh1, hp1⟩ := cfgStepAssign_sound S (c1 := exec (.load d a) c) hHP hsat_cur hstepA hrv
            rfl rfl (by simp [exec, RAMData.set]) (fun i hi => by simp [exec, RAMData.set, hi])
          exact finishStep (exec (.load d a) c) rfl rfl hsat1 hkr1 hh1 hp1
            (fun B1 hB1 => TouchedBelow.of_insert rfl (lt_of_lt_of_le haB hB1)) hrun hT
        have ha_sat := hsat_cur.2.2.2.2.2.2.2.2 a
        cases hva : (stOf (c.pc - o)).regs a with
        | top | k _ | wVal | dOff _ | pOff _ | divW => rw [hva] at hstep; simp at hstep
        | fOff off =>
          rw [hva] at hstep ha_sat; dsimp only at hstep
          by_cases hok : S.allowFRd off = true
          swap
          · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
          simp only [hok, ↓reduceIte, Option.some.injEq] at hstep
          refine hloadStep _ ?_ (hFB off (Or.inl hok) ha_sat.1 _ ha_sat.2 _ (by simp [exec]; have := hsat_cur.1; omega)) hstep.symm
          cases hrs : S.resSlot with
          | none => trivial
          | some rs =>
            dsimp only
            split_ifs with heq
            · simp only [beq_iff_eq] at heq; subst heq
              simp only [cfgValSat, Nat.add_zero]
              exact hsat_cur.2.2.2.2.2.2.1 off hrs _ ha_sat.2
            · trivial
        | hOff off =>
          rw [hva] at hstep ha_sat; dsimp only at hstep
          by_cases hok : (S.useH && decide (off ≤ S.maxH)) = true
          swap
          · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
          simp only [hok, ↓reduceIte, Option.some.injEq] at hstep
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          have hlt : c.data.regs a < B (exec (.load d a) c) := by
            have := hHB hok.1 (exec (.load d a) c) (by simp [exec]; have := hsat_cur.1; omega)
            have h2 := (hsat_cur.2.2.2.1 hok.1).2
            have hsm := hsat_cur.2.1
            have h1 := hsat_cur.1
            have htm : (exec (.load d a) c).time = c.time + 1 := rfl
            rw [htm] at this
            rw [ha_sat.2, show c.time + 1 - t0 = (c.time - t0) + 1 by omega, Nat.mul_add] at *
            omega
          exact hloadStep .top trivial hlt hstep.symm
        | rOff off =>
          rw [hva] at hstep ha_sat; dsimp only at hstep
          by_cases hok : off ≤ S.maxR
          swap
          · simp only [hok, ↓reduceIte] at hstep; cases hstep
          simp only [hok, ↓reduceIte, Option.some.injEq] at hstep
          have hlt : c.data.regs a < B (exec (.load d a) c) := by
            have := hRB (exec (.load d a) c) (by simp [exec]; have := hsat_cur.1; omega)
            rw [ha_sat]; omega
          exact hloadStep .top trivial hlt hstep.symm
        | sOff off =>
          rw [hva] at hstep ha_sat; dsimp only at hstep
          by_cases hok : (S.useP && decide (off ≤ S.maxS)) = true
          swap
          · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
          simp only [hok, ↓reduceIte, Option.some.injEq] at hstep
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          have hlt : c.data.regs a < B (exec (.load d a) c) := by
            have := hSB hok.1 (exec (.load d a) c) (by simp [exec]; have := hsat_cur.1; omega)
            have hp_le := (hsat_cur.2.2.2.2.1 hok.1).2.2
            have h1 := hsat_cur.1
            have hdiv : c.data.regs S.pReg / w ≤ (pBase + S.rateP * (c.time + 1 - t0)) / w :=
              Nat.div_le_div_right (by rw [show c.time + 1 - t0 = (c.time - t0) + 1 by omega, Nat.mul_add]; omega)
            have htm : (exec (.load d a) c).time = c.time + 1 := rfl
            rw [htm] at this
            rw [ha_sat.2]; omega
          exact hloadStep .top trivial hlt hstep.symm
      | store a v =>
        simp only [hinstr, cfgStep] at hstep
        have hi' : p[c.pc]? = some (.store a v) := by simpa [hinstr, shiftInstr] using hi
        obtain ⟨hT, -, hrun⟩ := runIn_simple_step_inv hR hi' rfl hc'
        have hstoreStep : ∀ (hneKM : ¬ KeepMem (c.data.regs a))
            (haB : c.data.regs a < B (exec (.store a v) c)),
            nst = { stOf (c.pc - o) with hSlack := (stOf (c.pc - o)).hSlack - S.rateH } →
            Goal := by
          intro hneKM haB hnst
          obtain ⟨ht0, hslMax, hf, hh, hp, hrr, hres, hkm, hregs⟩ := hsat_cur
          have hsat1 : cfgStSat S w fVal hMin hBase rVal dVal pBase t0 KeepMem m_ref (exec (.store a v) c) nst := by
            rw [hnst]
            refine ⟨by simp [exec]; omega, by dsimp only; omega, hf, fun huH => ?_, fun huP => ?_, hrr,
              fun rs hrs z hz => ?_, fun z hz => ?_, hregs⟩
            · have ⟨h1, h2⟩ := hh huH; simp only [exec]
              rw [show c.time + 1 - t0 = (c.time - t0) + 1 by omega, Nat.mul_add, Nat.mul_one]
              exact ⟨h1, by omega⟩
            · have ⟨h1, h2, h3⟩ := hp huP; simp only [exec]
              rw [show c.time + 1 - t0 = (c.time - t0) + 1 by omega, Nat.mul_add]
              exact ⟨h1, h2, by omega⟩
            · have hne : z ≠ c.data.regs a := fun e => hneKM (e ▸ hres_keep rs hrs z hz)
              simp only [exec, Function.update_of_ne hne]; exact hres rs hrs z hz
            · have hne : z ≠ c.data.regs a := fun e => hneKM (e ▸ hz)
              simp only [exec, Function.update_of_ne hne]; exact hkm z hz
          exact finishStep (exec (.store a v) c) rfl rfl hsat1
            (fun _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)
            (fun B1 hB1 => TouchedBelow.of_insert rfl (lt_of_lt_of_le haB hB1)) hrun hT
        have ha_sat := hsat_cur.2.2.2.2.2.2.2.2 a
        cases hva : (stOf (c.pc - o)).regs a with
        | top | k _ | wVal | dOff _ | pOff _ | divW => rw [hva] at hstep; simp at hstep
        | fOff off =>
          rw [hva] at hstep ha_sat; dsimp only at hstep
          by_cases hok : S.allowFWr off = true
          swap
          · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
          simp only [hok, ↓reduceIte, Option.some.injEq] at hstep
          exact hstoreStep (hkeepF off hok ha_sat.1 _ ha_sat.2)
            (hFB off (Or.inr hok) ha_sat.1 _ ha_sat.2 _ (by simp [exec]; have := hsat_cur.1; omega)) hstep.symm
        | hOff off =>
          rw [hva] at hstep ha_sat; dsimp only at hstep
          by_cases hok : (S.useH && decide (off ≤ S.maxH)) = true
          swap
          · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
          simp only [hok, ↓reduceIte, Option.some.injEq] at hstep
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          have hneKM : ¬ KeepMem (c.data.regs a) :=
            hkeepH hok.1 _ (by have := (hsat_cur.2.2.2.1 hok.1).1; rw [ha_sat.2]; omega)
          have hlt : c.data.regs a < B (exec (.store a v) c) := by
            have := hHB hok.1 (exec (.store a v) c) (by simp [exec]; have := hsat_cur.1; omega)
            have h2 := (hsat_cur.2.2.2.1 hok.1).2; have hsm := hsat_cur.2.1; have h1 := hsat_cur.1
            have htm : (exec (.store a v) c).time = c.time + 1 := rfl
            rw [htm] at this
            rw [ha_sat.2, show c.time + 1 - t0 = (c.time - t0) + 1 by omega, Nat.mul_add] at *
            omega
          exact hstoreStep hneKM hlt hstep.symm
        | rOff off =>
          rw [hva] at hstep ha_sat; dsimp only at hstep
          by_cases hok : off ≤ S.maxR
          swap
          · simp only [hok, ↓reduceIte] at hstep; cases hstep
          simp only [hok, ↓reduceIte, Option.some.injEq] at hstep
          exact hstoreStep (ha_sat ▸ hkeepR off hok)
            (by have := hRB (exec (.store a v) c) (by simp [exec]; have := hsat_cur.1; omega); rw [ha_sat]; omega)
            hstep.symm
        | sOff off =>
          rw [hva] at hstep ha_sat; dsimp only at hstep
          by_cases hok : (S.useP && decide (off ≤ S.maxS)) = true
          swap
          · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
          simp only [hok, ↓reduceIte, Option.some.injEq] at hstep
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          have hneKM : ¬ KeepMem (c.data.regs a) :=
            hkeepS hok.1 _ (by rw [ha_sat.2]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
          have hlt : c.data.regs a < B (exec (.store a v) c) := by
            have := hSB hok.1 (exec (.store a v) c) (by simp [exec]; have := hsat_cur.1; omega)
            have hp_le := (hsat_cur.2.2.2.2.1 hok.1).2.2; have h1 := hsat_cur.1
            have hdiv : c.data.regs S.pReg / w ≤ (pBase + S.rateP * (c.time + 1 - t0)) / w :=
              Nat.div_le_div_right (by rw [show c.time + 1 - t0 = (c.time - t0) + 1 by omega, Nat.mul_add]; omega)
            have htm : (exec (.store a v) c).time = c.time + 1 := rfl
            rw [htm] at this
            rw [ha_sat.2]; omega
          exact hstoreStep hneKM hlt hstep.symm
      | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
        simp [hinstr, cfgStep] at hstep
    · rw [runIn_eq_ite, ite_eq_right hR] at hc'
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
      rcases hc' with rfl
      simp only [InR] at hR
      have hpc_eq : c'.pc = o + code0.length := by omega
      exact ⟨hpc_eq, hEnd hpc_eq, le_rfl, fun _ _ => rfl, fun _ => le_rfl, fun _ => le_rfl,
        le_rfl, TouchedBelow.refl (B c') c'⟩

end Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCfg
