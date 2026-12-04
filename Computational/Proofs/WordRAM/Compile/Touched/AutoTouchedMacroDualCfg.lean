/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCfg -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroMono -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.BitCopy -- proof-setup: allow-public-import

/-!
# Certificate-Checking Dual-Stream CFG Touched Engine (`AutoTouchedMacroDualCfg`)

A fast, kernel-friendly (`O(1)` register/scratch access via `V16`, `O(log N)` PC table via `BTree`,
strictly `std3` `by decide`) certificate-checking abstract interpreter over 16-register Word-RAM CFGs.

Tracks simultaneously:
- Fixed frame/heap scratch base `regHp = hp` with exact 16-slot abstract scratch memory `scr : V16 DCVal`
- Monotone output bit-stream `(xD = dVal, xP ≤ P0 + rateP * (t - t0) + pSlack)` (`useD`)
- Monotone input bit-stream `(xA ≤ aMax, xS ≤ S0 + rateS * (t - t0) + sSlack)` with `.sSave` save/restore
- Monotone scratch-stored table cursor (`hp + 16 ≤ val ≤ hp + 16 + (t - t0) + tSlack`) (`useT`)
- Exact constants `.k n` and upper bounds `.leK n` (e.g., `rdBitCode` produces `.leK 1`).

The table generator `dcBuildTable` is **completely untrusted** (needs zero proofs!); only the tiny
single-pass verifier `dcVerify` is proved sound (`dcCheck_mono`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroDualCfg

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.RamLib.Run (runIn runIn_eq_ite InR)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp)
open Computational.Proofs.WordRAM.Compile.Prims (exec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xD xP xA xS)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore (runIn_jump_inv
  runIn_branch_inv runIn_simple_step_inv)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroMono (MonoPT)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCfg (shiftInstr shiftCode
  shiftCode_length shiftCode_getElem)

/-! ## §1. Constant-Time `V16` & Logarithmic `BTree` -/

structure V4 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  deriving DecidableEq, Repr

structure V16 (α : Type) where
  q0 : V4 α
  q1 : V4 α
  q2 : V4 α
  q3 : V4 α
  deriving DecidableEq, Repr

@[expose] def V4.get {α : Type} (v : V4 α) : Nat → α
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | _ => v.v3

@[expose] def V4.set {α : Type} (v : V4 α) (i : Nat) (x : α) : V4 α :=
  match i with
  | 0 => { v with v0 := x } | 1 => { v with v1 := x }
  | 2 => { v with v2 := x } | _ => { v with v3 := x }

@[expose] def V4.map {α β : Type} (f : α → β) (v : V4 α) : V4 β :=
  ⟨f v.v0, f v.v1, f v.v2, f v.v3⟩

@[expose] def V4.map2 {α β γ : Type} (f : α → β → γ) (a : V4 α) (b : V4 β) : V4 γ :=
  ⟨f a.v0 b.v0, f a.v1 b.v1, f a.v2 b.v2, f a.v3 b.v3⟩

@[expose] def V4.all2 {α β : Type} (f : α → β → Bool) (a : V4 α) (b : V4 β) : Bool :=
  f a.v0 b.v0 && f a.v1 b.v1 && f a.v2 b.v2 && f a.v3 b.v3

@[expose] def V16.get {α : Type} (v : V16 α) (i : Fin numRegs) : α :=
  match i.val / 4 with
  | 0 => v.q0.get (i.val % 4) | 1 => v.q1.get (i.val % 4)
  | 2 => v.q2.get (i.val % 4) | _ => v.q3.get (i.val % 4)

@[expose] def V16.set {α : Type} (v : V16 α) (i : Fin numRegs) (x : α) : V16 α :=
  match i.val / 4 with
  | 0 => { v with q0 := v.q0.set (i.val % 4) x }
  | 1 => { v with q1 := v.q1.set (i.val % 4) x }
  | 2 => { v with q2 := v.q2.set (i.val % 4) x }
  | _ => { v with q3 := v.q3.set (i.val % 4) x }

@[expose] def V16.ofFn {α : Type} (f : Fin numRegs → α) : V16 α :=
  ⟨⟨f ⟨0, by decide⟩, f ⟨1, by decide⟩, f ⟨2, by decide⟩, f ⟨3, by decide⟩⟩,
   ⟨f ⟨4, by decide⟩, f ⟨5, by decide⟩, f ⟨6, by decide⟩, f ⟨7, by decide⟩⟩,
   ⟨f ⟨8, by decide⟩, f ⟨9, by decide⟩, f ⟨10, by decide⟩, f ⟨11, by decide⟩⟩,
   ⟨f ⟨12, by decide⟩, f ⟨13, by decide⟩, f ⟨14, by decide⟩, f ⟨15, by decide⟩⟩⟩

@[expose] def V16.map {α β : Type} (f : α → β) (v : V16 α) : V16 β :=
  ⟨v.q0.map f, v.q1.map f, v.q2.map f, v.q3.map f⟩

@[expose] def V16.map2 {α β γ : Type} (f : α → β → γ) (a : V16 α) (b : V16 β) : V16 γ :=
  ⟨a.q0.map2 f b.q0, a.q1.map2 f b.q1, a.q2.map2 f b.q2, a.q3.map2 f b.q3⟩

@[expose] def V16.all2 {α β : Type} (f : α → β → Bool) (a : V16 α) (b : V16 β) : Bool :=
  a.q0.all2 f b.q0 && a.q1.all2 f b.q1 && a.q2.all2 f b.q2 && a.q3.all2 f b.q3

private theorem V16.get_set_self {α : Type} (v : V16 α) (i : Fin numRegs) (x : α) :
    (v.set i x).get i = x := by
  fin_cases i <;> rfl

private theorem V16.get_set_ne {α : Type} (v : V16 α) (i j : Fin numRegs) (x : α) (h : j ≠ i) :
    (v.set i x).get j = v.get j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

private theorem V16.get_map {α β : Type} (f : α → β) (v : V16 α) (i : Fin numRegs) :
    (v.map f).get i = f (v.get i) := by
  fin_cases i <;> rfl

private theorem V16.all2_get {α β : Type} {f : α → β → Bool} {a : V16 α} {b : V16 β}
    (h : a.all2 f b = true) (i : Fin numRegs) : f (a.get i) (b.get i) = true := by
  simp only [V16.all2, V4.all2, Bool.and_eq_true] at h
  fin_cases i <;> simp only [V16.get, V4.get] <;> simp_all

private theorem V16.get_ofFn {α : Type} (f : Fin numRegs → α) (i : Fin numRegs) :
    (V16.ofFn f).get i = f i := by
  fin_cases i <;> rfl

private theorem V16.get_map2 {α β γ : Type} (f : α → β → γ) (a : V16 α) (b : V16 β) (i : Fin numRegs) :
    (a.map2 f b).get i = f (a.get i) (b.get i) := by
  fin_cases i <;> rfl

private theorem V16.all2_of_get {α β : Type} {f : α → β → Bool} {a : V16 α} {b : V16 β}
    (h : ∀ i : Fin numRegs, f (a.get i) (b.get i) = true) : a.all2 f b = true := by
  simp only [V16.all2, V4.all2, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · exact h ⟨0, by decide⟩
  · exact h ⟨1, by decide⟩
  · exact h ⟨2, by decide⟩
  · exact h ⟨3, by decide⟩
  · exact h ⟨4, by decide⟩
  · exact h ⟨5, by decide⟩
  · exact h ⟨6, by decide⟩
  · exact h ⟨7, by decide⟩
  · exact h ⟨8, by decide⟩
  · exact h ⟨9, by decide⟩
  · exact h ⟨10, by decide⟩
  · exact h ⟨11, by decide⟩
  · exact h ⟨12, by decide⟩
  · exact h ⟨13, by decide⟩
  · exact h ⟨14, by decide⟩
  · exact h ⟨15, by decide⟩

/-! ## §2. Abstract Domain, Stepper, Untrusted Fixpoint Builder, and Verifier -/

inductive DCVal where
  | top
  | k (n : Nat)
  | leK (n : Nat)
  | fOff (d : Nat)
  | wVal
  | dOff (d : Nat)
  | pOff (d : Nat)
  | pDivW
  | dStream (d : Nat)
  | aOff (d : Nat)
  | sOff (d : Nat)
  | sSave
  | sDivW
  | aStream (d : Nat)
  | tOff (d : Nat)
  deriving DecidableEq, Repr

structure DCSt where
  regs : V16 DCVal
  scr : V16 DCVal
  pSlack : Nat
  sSlack : Nat
  tSlack : Nat
  deriving DecidableEq, Repr

structure DCSpec where
  useD : Bool := false
  useT : Bool := false
  rateP : Nat := 2
  rateS : Nat := 32
  maxPSlack : Nat := 64
  maxSSlack : Nat := 1024
  maxTSlack : Nat := 16
  hdrPSlack : Nat := 0
  postPSlack : Nat := 0
  postSSlack : Nat := 0
  postTSlack : Nat := 0
  keep : Fin numRegs → Bool
  allowFWr : Fin numRegs → Bool
  init : DCSt
  postReq : DCSt → Bool := fun _ => true

@[expose] def valLe : DCVal → DCVal → Bool
  | _, .top => true
  | .k a, .k b => a == b
  | .k a, .leK b => decide (a ≤ b)
  | .leK a, .leK b => decide (a ≤ b)
  | .fOff a, .fOff b => a == b
  | .wVal, .wVal => true
  | .dOff a, .dOff b => a == b
  | .pOff a, .pOff b => a == b
  | .pDivW, .pDivW => true
  | .dStream a, .dStream b => a == b
  | .aOff a, .aOff b => decide (a ≤ b)
  | .sOff a, .sOff b => decide (a ≤ b)
  | .sOff d, .sSave => d == 0
  | .sSave, .sSave => true
  | .sDivW, .sDivW => true
  | .aStream a, .aStream b => decide (a ≤ b)
  | .tOff a, .tOff b => decide (a ≤ b)
  | _, _ => false

@[expose] def valEq : DCVal → DCVal → Bool
  | .top, .top | .wVal, .wVal | .pDivW, .pDivW | .sSave, .sSave | .sDivW, .sDivW => true
  | .k a, .k b | .leK a, .leK b | .fOff a, .fOff b | .dOff a, .dOff b
  | .pOff a, .pOff b | .dStream a, .dStream b | .aOff a, .aOff b
  | .sOff a, .sOff b | .aStream a, .aStream b | .tOff a, .tOff b => a == b
  | _, _ => false

@[expose] def valJoin (a b : DCVal) : DCVal :=
  if valEq a b then a
  else match a, b with
  | .k x, .k y => if max x y ≤ 2 then .leK (max x y) else .top
  | .k x, .leK y | .leK y, .k x => if max x y ≤ 2 then .leK (max x y) else .top
  | .leK x, .leK y => if max x y ≤ 2 then .leK (max x y) else .top
  | .aOff x, .aOff y => if max x y ≤ 2 then .aOff (max x y) else .top
  | .sOff x, .sOff y => if max x y ≤ 2 then .sOff (max x y) else .top
  | .sOff 0, .sSave | .sSave, .sOff 0 => .sSave
  | .aStream x, .aStream y => if max x y ≤ 2 then .aStream (max x y) else .top
  | .tOff x, .tOff y => if max x y ≤ 2 then .tOff (max x y) else .top
  | _, _ => .top

@[expose] def dcLe (a b : DCSt) : Bool :=
  decide (a.pSlack ≤ b.pSlack) &&
  decide (a.sSlack ≤ b.sSlack) &&
  decide (a.tSlack ≤ b.tSlack) &&
  a.regs.all2 valLe b.regs &&
  a.scr.all2 valLe b.scr

@[expose] def dcJoin (a b : DCSt) : DCSt :=
  ⟨a.regs.map2 valJoin b.regs, a.scr.map2 valJoin b.scr,
   max a.pSlack b.pSlack, max a.sSlack b.sSlack, max a.tSlack b.tSlack⟩

@[expose] def clearPVal : DCVal → DCVal
  | .pOff _ | .pDivW | .dStream _ => .top
  | v => v

@[expose] def clearSVal : DCVal → DCVal
  | .sOff 0 => .sSave
  | .sOff _ | .sDivW | .aStream _ => .top
  | v => v

@[expose] def dcEvalBin (op : RAMBinOp) (va vb : DCVal) : DCVal :=
  match op, va, vb with
  | .add, .k a, .k b => .k (a + b)
  | .add, .k a, .leK b | .add, .leK b, .k a => .leK (a + b)
  | .add, .leK a, .leK b => .leK (a + b)
  | .add, .fOff d, .k b | .add, .k b, .fOff d => if d + b < 16 then .fOff (d + b) else .top
  | .add, .dOff d, .k b | .add, .k b, .dOff d => .dOff (d + b)
  | .add, .pOff d, .k b | .add, .k b, .pOff d => .pOff (d + b)
  | .add, .dOff d, .pDivW | .add, .pDivW, .dOff d => .dStream d
  | .add, .dStream d, .k b | .add, .k b, .dStream d => .dStream (d + b)
  | .add, .aOff d, .k b | .add, .k b, .aOff d => .aOff (d + b)
  | .add, .sOff d, .k b | .add, .k b, .sOff d => .sOff (d + b)
  | .add, .sOff d, .leK b | .add, .leK b, .sOff d => .sOff (d + b)
  | .add, .aOff d, .sDivW | .add, .sDivW, .aOff d => .aStream d
  | .add, .aStream d, .k b | .add, .k b, .aStream d => .aStream (d + b)
  | .add, .tOff d, .k b | .add, .k b, .tOff d => .tOff (d + b)
  | .sub, .k a, .k b => .k (a - b)
  | .sub, .k a, .leK _ => .leK a
  | .sub, .leK a, .k b => .leK (a - b)
  | .sub, .leK a, .leK _ => .leK a
  | .sub, .aOff d, .k b => .aOff (d - b)
  | .mul, .k a, .k b => .k (a * b)
  | .mul, .k a, .leK b | .mul, .leK b, .k a => .leK (a * b)
  | .mul, .leK a, .leK b => .leK (a * b)
  | .and, _, .k b | .and, .k b, _ => .leK b
  | .and, _, .leK b | .and, .leK b, _ => .leK b
  | .or, .k a, .k b => .k (a ||| b)
  | .shiftLeft, .k a, .k b => if b ≤ 16 then .k (a <<< b) else .top
  | .div, .pOff 0, .wVal => .pDivW
  | .div, .sOff 0, .wVal => .sDivW
  | _, _, _ => .top

@[expose] def dcCanWrite (S : DCSpec) (d : Fin numRegs) : Bool :=
  !S.keep d && d != regHp && d != xW && (!S.useD || d != xD)

@[expose] def dcStepAssign (S : DCSpec) (st : DCSt) (d : Fin numRegs) (v : DCVal) : Option DCSt :=
  if !dcCanWrite S d then none
  else if S.useD && d == xP then
    match v with
    | .pOff dp =>
      let np := (st.pSlack + dp) - S.rateP
      if np ≤ S.maxPSlack then
        some ⟨(st.regs.map clearPVal).set xP (.pOff 0), st.scr.map clearPVal,
              np, st.sSlack - S.rateS, st.tSlack - 1⟩
      else none
    | _ => none
  else if d == xS then
    match v with
    | .k 0 | .sSave =>
      some ⟨(st.regs.map clearSVal).set xS (.sOff 0),
            st.scr.map clearSVal,
            st.pSlack - S.rateP, st.sSlack - S.rateS, st.tSlack - 1⟩
    | .sOff ds =>
      let ns := (st.sSlack + ds) - S.rateS
      if ns ≤ S.maxSSlack then
        some ⟨(st.regs.map clearSVal).set xS (.sOff 0),
              st.scr.map clearSVal,
              st.pSlack - S.rateP, ns, st.tSlack - 1⟩
      else none
    | _ => none
  else
    some ⟨st.regs.set d v, st.scr, st.pSlack - S.rateP, st.sSlack - S.rateS, st.tSlack - 1⟩

@[expose] def dcStep (S : DCSpec) (hi pc : Nat) (st : DCSt) (i : RAMInstr numRegs) :
    Option (List (Nat × DCSt)) :=
  match i with
  | .const d n => (dcStepAssign S st d (.k n)).map fun s => [(pc + 1, s)]
  | .copy d s => (dcStepAssign S st d (st.regs.get s)).map fun s' => [(pc + 1, s')]
  | .bin op d a b =>
    (dcStepAssign S st d (dcEvalBin op (st.regs.get a) (st.regs.get b))).map fun s' => [(pc + 1, s')]
  | .load d a =>
    if !dcCanWrite S d || (S.useD && d == xP) then none
    else
      match st.regs.get a with
      | .fOff off =>
        if h : off < 16 then
          let rv := st.scr.get ⟨off, h⟩
          (dcStepAssign S st d rv).map fun s' => [(pc + 1, s')]
        else none
      | .dStream off =>
        if S.useD && off ≤ 1 then
          (dcStepAssign S st d .top).map fun s' => [(pc + 1, s')]
        else none
      | .aOff off =>
        if off ≤ 2 then
          (dcStepAssign S st d .top).map fun s' => [(pc + 1, s')]
        else none
      | .aStream off =>
        if off ≤ 2 then
          (dcStepAssign S st d .top).map fun s' => [(pc + 1, s')]
        else none
      | .tOff off =>
        if S.useT && off ≤ 2 then
          (dcStepAssign S st d .top).map fun s' => [(pc + 1, s')]
        else none
      | _ => none
  | .store a v =>
    match st.regs.get a with
    | .fOff off =>
      if h : off < 16 then
        let fk : Fin numRegs := ⟨off, h⟩
        if S.allowFWr fk then
          match st.regs.get v with
          | .tOff dt =>
            let nt := (st.tSlack + dt) - 1
            if S.useT && nt ≤ S.maxTSlack then
              some [(pc + 1, ⟨st.regs, st.scr.set fk (.tOff 0),
                st.pSlack - S.rateP, st.sSlack - S.rateS, nt⟩)]
            else none
          | vv =>
            some [(pc + 1, ⟨st.regs, st.scr.set fk vv,
              st.pSlack - S.rateP, st.sSlack - S.rateS, st.tSlack - 1⟩)]
        else none
      else none
    | .dStream off =>
      if S.useD && off ≤ 1 then
        some [(pc + 1, ⟨st.regs, st.scr, st.pSlack - S.rateP, st.sSlack - S.rateS, st.tSlack - 1⟩)]
      else none
    | .tOff off =>
      if S.useT && off ≤ 2 then
        some [(pc + 1, ⟨st.regs, st.scr, st.pSlack - S.rateP, st.sSlack - S.rateS, st.tSlack - 1⟩)]
      else none
    | _ => none
  | .jump tgt =>
    if tgt ≤ hi then
      some [(tgt, ⟨st.regs, st.scr, st.pSlack - S.rateP, st.sSlack - S.rateS, st.tSlack - 1⟩)]
    else none
  | .branch _ tgt =>
    if tgt ≤ hi then
      let st' : DCSt := ⟨st.regs, st.scr, st.pSlack - S.rateP, st.sSlack - S.rateS, st.tSlack - 1⟩
      some [(pc + 1, st'), (tgt, st')]
    else none
  | _ => none

@[expose] def collectBackTgts : Nat → List (RAMInstr numRegs) → List Nat → List Nat
  | _, [], acc => acc
  | pc, i :: rest, acc =>
    let acc' := match i with
      | .jump tgt | .branch _ tgt => if tgt ≤ pc && !acc.contains tgt then tgt :: acc else acc
      | _ => acc
    collectBackTgts (pc + 1) rest acc'

@[expose] def widenVal (keepXA isXA isScr isScr2 : Bool) : DCVal → DCVal
  | .fOff 0 => .fOff 0
  | .wVal => .wVal
  | .dOff 0 => .dOff 0
  | .pOff 0 => .pOff 0
  | .sOff 0 => if isScr then .sSave else .sOff 0
  | .sSave => if isScr then .sSave else .top
  | .tOff 0 => if isScr then .tOff 0 else .top
  | .aOff 0 => if isScr || (isXA && keepXA) then .aOff 0 else .top
  | .aOff 1 => if isScr || (isXA && keepXA) then .aOff 1 else .top
  | .k n => if isScr2 && n ≤ 2 then .leK 2 else .top
  | .leK n => if isScr2 && n ≤ 2 then .leK 2 else .top
  | _ => .top

@[expose] def widenSt (hdrP : Nat) (keepXA : Bool) (st : DCSt) : DCSt :=
  let regs := V16.ofFn fun i => widenVal keepXA (i == xA) false false (st.regs.get i)
  let scr := V16.ofFn fun k => widenVal true false true (k.val == 2) (st.scr.get k)
  ⟨regs, scr, max st.pSlack hdrP, st.sSlack, st.tSlack⟩

@[expose] def popPend (pc : Nat) :
    List (Nat × DCSt) → Option DCSt → List (Nat × DCSt) → Option DCSt × List (Nat × DCSt)
  | [], cur, acc => (cur, acc)
  | (t, s) :: rest, cur, acc =>
    if t == pc then
      let cur' := match cur with | none => some s | some c => some (dcJoin c s)
      popPend pc rest cur' acc
    else popPend pc rest cur ((t, s) :: acc)

@[expose] def addPend (t : Nat) (s : DCSt) : List (Nat × DCSt) → List (Nat × DCSt)
  | [] => [(t, s)]
  | (t0, s0) :: rest =>
    if t0 == t then (t0, dcJoin s0 s) :: rest
    else (t0, s0) :: addPend t s rest

@[expose] def findHdr (t : Nat) : List (Nat × DCSt) → Option DCSt
  | [] => none
  | (t0, s0) :: rest => if t0 == t then some s0 else findHdr t rest

@[expose] def dcPostOk (S : DCSpec) (st : DCSt) : Bool :=
  decide (st.pSlack ≤ S.postPSlack) &&
  decide (st.sSlack ≤ S.postSSlack) &&
  decide (st.tSlack ≤ S.postTSlack) &&
  S.postReq st

@[expose] def dcStepEdge (S : DCSpec) (hi pc : Nat) (hdrs : List (Nat × DCSt))
    (acc : Bool × Option DCSt × List (Nat × DCSt)) (e : Nat × DCSt) :
    Bool × Option DCSt × List (Nat × DCSt) :=
  let (ok, ncur, npend) := acc
  if !ok then (false, none, [])
  else if e.1 == hi then
    (dcPostOk S e.2, ncur, npend)
  else if e.1 == pc + 1 then
    let ncur' := match ncur with | none => some e.2 | some c => some (dcJoin c e.2)
    (true, ncur', npend)
  else if pc + 1 < e.1 then
    (decide (e.1 < hi), ncur, addPend e.1 e.2 npend)
  else
    match findHdr e.1 hdrs with
    | some hst => (dcLe e.2 hst, ncur, npend)
    | none => (false, none, [])

@[expose] def dcSinglePassAux (S : DCSpec) (hi : Nat) (backTgts : List Nat) (keepXA : Nat → Bool) :
    Nat → List (RAMInstr numRegs) → Option DCSt → List (Nat × DCSt) → List (Nat × DCSt) → Bool
  | _, [], cur, pend, _ =>
    let (cur', pend') := popPend hi pend cur []
    pend'.isEmpty && match cur' with | none => true | some st => dcPostOk S st
  | pc, i :: rest, cur, pend, hdrs =>
    let (cur0, pend0) := popPend pc pend cur []
    match cur0 with
    | none => dcSinglePassAux S hi backTgts keepXA (pc + 1) rest none pend0 hdrs
    | some st0 =>
      let (st, hdrs1) :=
        if backTgts.contains pc then
          let w := widenSt S.hdrPSlack (keepXA pc) st0
          (w, (pc, w) :: hdrs)
        else (st0, hdrs)
      if decide (st.pSlack ≤ S.maxPSlack) && decide (st.sSlack ≤ S.maxSSlack) && decide (st.tSlack ≤ S.maxTSlack) then
        match dcStep S hi pc st i with
        | none => false
        | some nxts =>
          let (ok, nextCur, pend1) := nxts.foldl (dcStepEdge S hi pc hdrs1) (true, none, pend0)
          if ok then dcSinglePassAux S hi backTgts keepXA (pc + 1) rest nextCur pend1 hdrs1
          else false
      else false

/-- Single-pass linear CFG verifier (sub-second in Lean's kernel on 1,000+ instructions!). -/
@[expose] def dcCheck (S : DCSpec) (code0 : List (RAMInstr numRegs))
    (keepXA : Nat → Bool := fun _ => true) : Bool :=
  let backTgts := collectBackTgts 0 code0 []
  decide (0 < code0.length) && dcSinglePassAux S code0.length backTgts keepXA 0 code0 (some S.init) [] []

/-! ## §3. Semantics & Soundness Proof -/

@[expose] def dcValSat (S : DCSpec) (w hp dVal aMax S0 t0 : Nat)
    (c : RAMCfg numRegs) (st : DCSt) (v : Nat) : DCVal → Prop
  | .top => True
  | .k n => v = n
  | .leK n => v ≤ n
  | .fOff d => d < 16 ∧ v = hp + d
  | .wVal => v = w
  | .dOff d => S.useD = true ∧ v = dVal + d
  | .pOff d => S.useD = true ∧ v = c.data.regs xP + d
  | .pDivW => S.useD = true ∧ v = c.data.regs xP / w
  | .dStream d => S.useD = true ∧ v = dVal + c.data.regs xP / w + d
  | .aOff d => v ≤ aMax + d
  | .sOff d => v ≤ c.data.regs xS + d ∧ c.data.regs xS ≤ S0 + S.rateS * (c.time - t0) + st.sSlack
  | .sSave => v ≤ S0 + S.rateS * (c.time - t0) + st.sSlack
  | .sDivW => v ≤ c.data.regs xS / w ∧ c.data.regs xS ≤ S0 + S.rateS * (c.time - t0) + st.sSlack
  | .aStream d => v ≤ aMax + c.data.regs xS / w + d ∧ c.data.regs xS ≤ S0 + S.rateS * (c.time - t0) + st.sSlack
  | .tOff d => S.useT = true ∧ hp + 16 ≤ v ∧ v ≤ hp + 16 + (c.time - t0) + st.tSlack + d

@[expose] def DCStSat (S : DCSpec) (w hp dVal P0 aMax S0 t0 : Nat)
    (c0 c : RAMCfg numRegs) (st : DCSt) : Prop :=
  t0 ≤ c.time ∧ c0.time ≤ c.time ∧
  c.data.regs regHp = hp ∧ c.data.regs xW = w ∧
  (S.useD = true → c.data.regs xD = dVal ∧ c.data.regs xP ≤ P0 + S.rateP * (c.time - t0) + st.pSlack) ∧
  (∀ i, S.keep i = true → c.data.regs i = c0.data.regs i) ∧
  (∀ z, z < hp → c.data.mem z = c0.data.mem z) ∧
  (∀ k : Fin numRegs, S.allowFWr k = false → c.data.mem (hp + k.val) = c0.data.mem (hp + k.val)) ∧
  (∀ i, dcValSat S w hp dVal aMax S0 t0 c st (c.data.regs i) (st.regs.get i)) ∧
  (∀ k : Fin numRegs, dcValSat S w hp dVal aMax S0 t0 c st (c.data.mem (hp + k.val)) (st.scr.get k))

private theorem slack_step (r t t0 s d : Nat) (ht : t0 ≤ t) :
    r * (t - t0) + s + d ≤ r * (t + 1 - t0) + ((s + d) - r) := by
  rw [show t + 1 - t0 = (t - t0) + 1 by omega, Nat.mul_add, Nat.mul_one]; omega

private theorem slack_drain (r t t0 s : Nat) (ht : t0 ≤ t) :
    r * (t - t0) + s ≤ r * (t + 1 - t0) + (s - r) := by
  simpa using slack_step r t t0 s 0 ht

private theorem touchedBelow_insert {B a : Nat} {c : RAMCfg numRegs} {c' : RAMCfg numRegs}
    (ht : c'.touched = insert a c.touched) (ha : a < B) : TouchedBelow B c c' := by
  intro z hz
  rw [Finset.mem_sdiff, ht, Finset.mem_insert] at hz
  rcases hz.1 with rfl | h
  · exact ha
  · exact absurd h hz.2

private theorem touchedBelow_eq {B : Nat} {c c' : RAMCfg numRegs}
    (ht : c'.touched = c.touched) : TouchedBelow B c c' := by
  intro z hz; rw [Finset.mem_sdiff, ht] at hz; exact absurd hz.1 hz.2

private theorem valLe_sound {S : DCSpec} {w hp dVal aMax S0 t0 v : Nat}
    {c : RAMCfg numRegs} {st1 st2 : DCSt}
    (hsS : st1.sSlack ≤ st2.sSlack) (htS : st1.tSlack ≤ st2.tSlack)
    {va vb : DCVal} (hle : valLe va vb = true)
    (h : dcValSat S w hp dVal aMax S0 t0 c st1 v va) :
    dcValSat S w hp dVal aMax S0 t0 c st2 v vb := by
  cases va <;> cases vb <;> simp only [valLe] at hle <;> try exact absurd hle (by decide)
  all_goals try simp only [beq_iff_eq, decide_eq_true_eq] at hle
  all_goals dsimp only [dcValSat] at h ⊢
  all_goals try exact trivial
  all_goals try omega
  all_goals try exact h
  all_goals try (subst hle; exact h)
  all_goals exact ⟨h.1, by omega⟩

private theorem dcLe_sound {S : DCSpec} {w hp dVal P0 aMax S0 t0 : Nat}
    {c0 c : RAMCfg numRegs} {st1 st2 : DCSt}
    (hle : dcLe st1 st2 = true) (h : DCStSat S w hp dVal P0 aMax S0 t0 c0 c st1) :
    DCStSat S w hp dVal P0 aMax S0 t0 c0 c st2 := by
  simp only [dcLe, Bool.and_eq_true, decide_eq_true_eq] at hle
  obtain ⟨⟨⟨⟨hpS, hsS⟩, htS⟩, hR⟩, hSc⟩ := hle
  obtain ⟨ht0, hct, hHp, hW, hD, hkp, hlo, hfw, hRs, hSs⟩ := h
  exact ⟨ht0, hct, hHp, hW,
    fun hD' => ⟨(hD hD').1, by have := (hD hD').2; omega⟩, hkp, hlo, hfw,
    fun i => valLe_sound hsS htS (V16.all2_get hR i) (hRs i),
    fun k => valLe_sound hsS htS (V16.all2_get hSc k) (hSs k)⟩

private theorem dcValSat_step_time {S : DCSpec} {w hp dVal aMax S0 t0 v : Nat}
    {c c' : RAMCfg numRegs} {st st' : DCSt}
    (hP : S.useD = true → c'.data.regs xP = c.data.regs xP)
    (hS : c'.data.regs xS = c.data.regs xS)
    (hsSl : S.rateS * (c.time - t0) + st.sSlack ≤ S.rateS * (c'.time - t0) + st'.sSlack)
    (htSl : (c.time - t0) + st.tSlack ≤ (c'.time - t0) + st'.tSlack)
    {dv : DCVal} (h : dcValSat S w hp dVal aMax S0 t0 c st v dv) :
    dcValSat S w hp dVal aMax S0 t0 c' st' v dv := by
  cases dv <;> dsimp only [dcValSat] at h ⊢
  all_goals try exact h
  · exact ⟨h.1, by rw [hP h.1]; exact h.2⟩
  · exact ⟨h.1, by rw [hP h.1]; exact h.2⟩
  · exact ⟨h.1, by rw [hP h.1]; exact h.2⟩
  · rw [hS]; exact ⟨h.1, by omega⟩
  · omega
  · rw [hS]; exact ⟨h.1, by omega⟩
  · rw [hS]; exact ⟨h.1, by omega⟩
  · exact ⟨h.1, h.2.1, by omega⟩

private theorem dcValSat_clearP {S : DCSpec} {w hp dVal aMax S0 t0 v : Nat}
    {c c' : RAMCfg numRegs} {st st' : DCSt}
    (hS : c'.data.regs xS = c.data.regs xS)
    (hsSl : S.rateS * (c.time - t0) + st.sSlack ≤ S.rateS * (c'.time - t0) + st'.sSlack)
    (htSl : (c.time - t0) + st.tSlack ≤ (c'.time - t0) + st'.tSlack)
    {dv : DCVal} (h : dcValSat S w hp dVal aMax S0 t0 c st v dv) :
    dcValSat S w hp dVal aMax S0 t0 c' st' v (clearPVal dv) := by
  cases dv <;> dsimp only [clearPVal, dcValSat] at h ⊢
  all_goals try exact trivial
  all_goals try exact h
  · rw [hS]; exact ⟨h.1, by omega⟩
  · omega
  · rw [hS]; exact ⟨h.1, by omega⟩
  · rw [hS]; exact ⟨h.1, by omega⟩
  · exact ⟨h.1, h.2.1, by omega⟩

private theorem dcValSat_clearS {S : DCSpec} {w hp dVal aMax S0 t0 v : Nat}
    {c c' : RAMCfg numRegs} {st st' : DCSt}
    (hP : S.useD = true → c'.data.regs xP = c.data.regs xP)
    (hsSl : S.rateS * (c.time - t0) + st.sSlack ≤ S.rateS * (c'.time - t0) + st'.sSlack)
    (htSl : (c.time - t0) + st.tSlack ≤ (c'.time - t0) + st'.tSlack)
    {dv : DCVal} (h : dcValSat S w hp dVal aMax S0 t0 c st v dv) :
    dcValSat S w hp dVal aMax S0 t0 c' st' v (clearSVal dv) := by
  cases dv with
  | sOff d =>
    cases d with
    | zero =>
      simp only [clearSVal, dcValSat] at h ⊢; omega
    | succ _ => exact trivial
  | sDivW | aStream _ => exact trivial
  | pOff _ | pDivW | dStream _ =>
    dsimp only [clearSVal, dcValSat] at h ⊢; exact ⟨h.1, by rw [hP h.1]; exact h.2⟩
  | sSave => dsimp only [clearSVal, dcValSat] at h ⊢; omega
  | tOff _ => dsimp only [clearSVal, dcValSat] at h ⊢; exact ⟨h.1, h.2.1, by omega⟩
  | top | k _ | leK _ | fOff _ | wVal | dOff _ | aOff _ => exact h

private theorem dcEvalBin_sound {S : DCSpec} {w hp dVal aMax S0 t0 va vb : Nat}
    {c : RAMCfg numRegs} {st : DCSt} {op : RAMBinOp} {da db : DCVal}
    (ha : dcValSat S w hp dVal aMax S0 t0 c st va da)
    (hb : dcValSat S w hp dVal aMax S0 t0 c st vb db) :
    dcValSat S w hp dVal aMax S0 t0 c st (op.eval va vb) (dcEvalBin op da db) := by
  cases op with
  | add =>
    cases da <;> cases db <;> dsimp only [dcEvalBin, RAMBinOp.eval]
    all_goals try exact trivial
    all_goals try (split <;> dsimp only [dcValSat] at ha hb ⊢ <;> first | exact trivial | exact ⟨‹_›, by omega⟩)
    all_goals dsimp only [dcValSat] at ha hb ⊢
    all_goals try omega
    all_goals try exact ⟨ha.1, by omega⟩
    all_goals try exact ⟨hb.1, by omega⟩
  | sub =>
    cases da <;> cases db <;> dsimp only [dcEvalBin, RAMBinOp.eval]
    all_goals try exact trivial
    all_goals dsimp only [dcValSat] at ha hb ⊢
    all_goals omega
  | mul =>
    cases da <;> cases db <;> dsimp only [dcEvalBin, RAMBinOp.eval]
    all_goals try exact trivial
    all_goals dsimp only [dcValSat] at ha hb ⊢
    · rw [ha, hb]
    · rw [ha]; exact Nat.mul_le_mul_left _ hb
    · rw [hb, Nat.mul_comm]; exact Nat.mul_le_mul_left _ ha
    · exact Nat.mul_le_mul ha hb
  | and =>
    cases da <;> cases db <;> dsimp only [dcEvalBin, RAMBinOp.eval]
    all_goals try exact trivial
    all_goals dsimp only [dcValSat] at ha hb ⊢
    all_goals try (rw [hb]; exact Nat.and_le_right)
    all_goals try (rw [ha]; exact Nat.and_le_left)
    all_goals try exact le_trans Nat.and_le_right hb
    all_goals try exact le_trans Nat.and_le_left ha
  | or =>
    cases da <;> cases db <;> dsimp only [dcEvalBin, RAMBinOp.eval]
    all_goals try exact trivial
    dsimp only [dcValSat] at ha hb ⊢; rw [ha, hb]
  | shiftLeft =>
    cases da <;> cases db <;> dsimp only [dcEvalBin, RAMBinOp.eval]
    all_goals try exact trivial
    split
    · dsimp only [dcValSat] at ha hb ⊢; rw [ha, hb]
    · exact trivial
  | div =>
    cases da with
    | pOff d =>
      cases d with
      | zero =>
        cases db with
        | wVal =>
          dsimp only [dcEvalBin, RAMBinOp.eval, dcValSat] at ha hb ⊢
          exact ⟨ha.1, by rw [ha.2, hb, Nat.add_zero]⟩
        | _ => exact trivial
      | succ _ => exact trivial
    | sOff d =>
      cases d with
      | zero =>
        cases db with
        | wVal =>
          dsimp only [dcEvalBin, RAMBinOp.eval, dcValSat] at ha hb ⊢
          rw [hb]; exact ⟨Nat.div_le_div_right (by omega), ha.2⟩
        | _ => exact trivial
      | succ _ => exact trivial
    | _ => exact trivial
  | mod | xor | shiftRight => exact trivial

private theorem dcStepAssign_sound {S : DCSpec} {w hp dVal P0 aMax S0 t0 : Nat}
    {c0 c : RAMCfg numRegs} {st st' : DCSt} {d : Fin numRegs} {v : Nat} {dv : DCVal}
    (hI : DCStSat S w hp dVal P0 aMax S0 t0 c0 c st)
    (hv : dcValSat S w hp dVal aMax S0 t0 c st v dv)
    (hstep : dcStepAssign S st d dv = some st')
    (c' : RAMCfg numRegs) (ht' : c'.time = c.time + 1)
    (hreg' : c'.data.regs = Function.update c.data.regs d v)
    (hmem' : c'.data.mem = c.data.mem) :
    DCStSat S w hp dVal P0 aMax S0 t0 c0 c' st' := by
  obtain ⟨ht0, hct, hHp, hW, hD, hkp, hlo, hfw, hRs, hSs⟩ := hI
  unfold dcStepAssign at hstep
  cases hcw : dcCanWrite S d with
  | false => simp [hcw] at hstep
  | true =>
    simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
    simp only [dcCanWrite, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, Bool.or_eq_true] at hcw
    obtain ⟨⟨⟨hnd_kp, hnd_hp⟩, hnd_w⟩, hnd_d⟩ := hcw
    have hnd_d' : S.useD = true → d ≠ xD := fun h =>
      hnd_d.elim (fun h1 => by rw [h] at h1; cases h1) id
    have hreg_ne : ∀ r, r ≠ d → c'.data.regs r = c.data.regs r := fun r hr => by
      rw [hreg', Function.update_of_ne hr]
    have hreg_eq : c'.data.regs d = v := by rw [hreg', Function.update_self]
    have hkp' : ∀ i, S.keep i = true → c'.data.regs i = c0.data.regs i := fun i hi => by
      have hne : i ≠ d := fun e => by rw [e, hnd_kp] at hi; cases hi
      rw [hreg_ne i hne]; exact hkp i hi
    have hHp' : c'.data.regs regHp = hp := (hreg_ne regHp hnd_hp.symm).trans hHp
    have hW' : c'.data.regs xW = w := (hreg_ne xW hnd_w.symm).trans hW
    have hlo' : ∀ z < hp, c'.data.mem z = c0.data.mem z := fun z hz => by rw [hmem']; exact hlo z hz
    have hfw' : ∀ k : Fin numRegs, S.allowFWr k = false → c'.data.mem (hp + k.val) = c0.data.mem (hp + k.val) :=
      fun k hk => by rw [hmem']; exact hfw k hk
    have hpDr := slack_drain S.rateP c.time t0 st.pSlack ht0
    have hsDr : S.rateS * (c.time - t0) + st.sSlack ≤ S.rateS * (c'.time - t0) + (st.sSlack - S.rateS) :=
      ht' ▸ slack_drain S.rateS c.time t0 st.sSlack ht0
    have htSl : (c.time - t0) + st.tSlack ≤ (c'.time - t0) + (st.tSlack - 1) := by omega
    split at hstep
    · rename_i hdxP
      simp only [Bool.and_eq_true, beq_iff_eq] at hdxP
      obtain ⟨huseD, rfl⟩ := hdxP
      cases dv with
      | pOff dp =>
        dsimp only at hstep; split at hstep
        · injection hstep with hst'; subst hst'
          dsimp only [dcValSat] at hv
          have hS' : c'.data.regs xS = c.data.regs xS := hreg_ne xS (by decide)
          have hpSl := slack_step S.rateP c.time t0 st.pSlack dp ht0
          refine ⟨by omega, by omega, hHp', hW',
            fun h => ⟨(hreg_ne xD (hnd_d' h).symm).trans (hD h).1,
              by dsimp only; rw [hreg_eq, hv.2, ht']; have := (hD h).2; omega⟩,
            hkp', hlo', hfw', fun i => ?_, fun k => ?_⟩
          · by_cases hi : i = xP
            · subst hi; rw [V16.get_set_self]; exact ⟨huseD, by omega⟩
            · rw [V16.get_set_ne _ _ _ _ hi, V16.get_map, hreg_ne i hi]
              exact dcValSat_clearP hS' hsDr htSl (hRs i)
          · rw [V16.get_map, hmem']; exact dcValSat_clearP hS' hsDr htSl (hSs k)
        · cases hstep
      | _ => cases hstep
    · split at hstep
      · rename_i hnotP hdxS
        simp only [beq_iff_eq] at hdxS; subst hdxS
        have hP' : S.useD = true → c'.data.regs xP = c.data.regs xP := fun _ => hreg_ne xP (by decide)
        cases dv with
        | k n =>
          cases n with
          | zero =>
            injection hstep with hst'; subst hst'
            dsimp only [dcValSat] at hv
            refine ⟨by omega, by omega, hHp', hW',
              fun h => ⟨(hreg_ne xD (hnd_d' h).symm).trans (hD h).1,
                by dsimp only; rw [hP' h, ht']; have := (hD h).2; omega⟩,
              hkp', hlo', hfw', fun i => ?_, fun k => ?_⟩
            · by_cases hi : i = xS
              · subst hi; rw [V16.get_set_self]; exact ⟨le_rfl, by rw [hreg_eq, hv]; exact Nat.zero_le _⟩
              · rw [V16.get_set_ne _ _ _ _ hi, V16.get_map, hreg_ne i hi]
                exact dcValSat_clearS hP' hsDr htSl (hRs i)
            · rw [V16.get_map, hmem']; exact dcValSat_clearS hP' hsDr htSl (hSs k)
          | succ _ => cases hstep
        | sSave =>
          injection hstep with hst'; subst hst'
          dsimp only [dcValSat] at hv
          refine ⟨by omega, by omega, hHp', hW',
            fun h => ⟨(hreg_ne xD (hnd_d' h).symm).trans (hD h).1,
              by dsimp only; rw [hP' h, ht']; have := (hD h).2; omega⟩,
            hkp', hlo', hfw', fun i => ?_, fun k => ?_⟩
          · by_cases hi : i = xS
            · subst hi; rw [V16.get_set_self]; exact ⟨le_rfl, by dsimp only; rw [hreg_eq]; omega⟩
            · rw [V16.get_set_ne _ _ _ _ hi, V16.get_map, hreg_ne i hi]
              exact dcValSat_clearS hP' hsDr htSl (hRs i)
          · rw [V16.get_map, hmem']; exact dcValSat_clearS hP' hsDr htSl (hSs k)
        | sOff ds =>
          dsimp only at hstep; split at hstep
          · injection hstep with hst'; subst hst'
            dsimp only [dcValSat] at hv
            have hsSt : S.rateS * (c.time - t0) + st.sSlack + ds ≤ S.rateS * (c'.time - t0) + ((st.sSlack + ds) - S.rateS) :=
              ht' ▸ slack_step S.rateS c.time t0 st.sSlack ds ht0
            have hsSt0 : S.rateS * (c.time - t0) + st.sSlack ≤ S.rateS * (c'.time - t0) + ((st.sSlack + ds) - S.rateS) := by omega
            refine ⟨by omega, by omega, hHp', hW',
              fun h => ⟨(hreg_ne xD (hnd_d' h).symm).trans (hD h).1,
                by dsimp only; rw [hP' h, ht']; have := (hD h).2; omega⟩,
              hkp', hlo', hfw', fun i => ?_, fun k => ?_⟩
            · by_cases hi : i = xS
              · subst hi; rw [V16.get_set_self]; exact ⟨le_rfl, by dsimp only; rw [hreg_eq]; omega⟩
              · rw [V16.get_set_ne _ _ _ _ hi, V16.get_map, hreg_ne i hi]
                exact dcValSat_clearS hP' hsSt0 htSl (hRs i)
            · rw [V16.get_map, hmem']; exact dcValSat_clearS hP' hsSt0 htSl (hSs k)
          · cases hstep
        | _ => cases hstep
      · rename_i hnotP hnotS
        injection hstep with hst'; subst hst'
        have hneS : d ≠ xS := fun e => by simp [e] at hnotS
        have hneP : S.useD = true → d ≠ xP := fun h e => by simp [h, e] at hnotP
        have hP' : S.useD = true → c'.data.regs xP = c.data.regs xP := fun h => hreg_ne xP (hneP h).symm
        have hS' : c'.data.regs xS = c.data.regs xS := hreg_ne xS hneS.symm
        refine ⟨by omega, by omega, hHp', hW',
          fun h => ⟨(hreg_ne xD (hnd_d' h).symm).trans (hD h).1,
            by dsimp only; rw [hP' h, ht']; have := (hD h).2; omega⟩,
          hkp', hlo', hfw', fun i => ?_, fun k => ?_⟩
        · by_cases hi : i = d
          · subst hi; rw [V16.get_set_self, hreg_eq]
            exact dcValSat_step_time hP' hS' hsDr htSl hv
          · rw [V16.get_set_ne _ _ _ _ hi, hreg_ne i hi]
            exact dcValSat_step_time hP' hS' hsDr htSl (hRs i)
        · rw [hmem']; exact dcValSat_step_time hP' hS' hsDr htSl (hSs k)

private theorem valLe_refl (v : DCVal) : valLe v v = true := by
  cases v <;> simp [valLe]

private theorem valLe_trans {a b c : DCVal} (h1 : valLe a b = true) (h2 : valLe b c = true) :
    valLe a c = true := by
  cases a <;> cases b <;> cases c <;> simp only [valLe] at h1 h2 ⊢
  all_goals try exact rfl
  all_goals try exact absurd h1 (by decide)
  all_goals try exact absurd h2 (by decide)
  all_goals simp only [beq_iff_eq, decide_eq_true_eq] at h1 h2 ⊢
  all_goals omega

private theorem valLe_join_left (a b : DCVal) : valLe a (valJoin a b) = true := by
  unfold valJoin
  split
  · exact valLe_refl a
  · cases a <;> cases b
    all_goals try exact rfl
    all_goals try (rename_i d _; cases d <;> rfl)
    all_goals (try dsimp only; split <;> simp [valLe])

private theorem valEq_eq {a b : DCVal} (h : valEq a b = true) : a = b := by
  cases a <;> cases b <;> simp only [valEq, beq_iff_eq] at h <;> cases h <;> rfl

private theorem valLe_join_right (a b : DCVal) : valLe b (valJoin a b) = true := by
  unfold valJoin
  split
  · rename_i h; have : a = b := valEq_eq h; subst this; exact valLe_refl _
  · cases a <;> cases b
    all_goals try exact rfl
    all_goals try (rename_i d _; cases d <;> rfl)
    all_goals (try dsimp only; split <;> simp [valLe])

private theorem valLe_widen (keepXA isXA isScr isScr2 : Bool) (v : DCVal) :
    valLe v (widenVal keepXA isXA isScr isScr2 v) = true := by
  cases v with
  | k n | leK n =>
    dsimp only [widenVal]; split
    · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [valLe, decide_eq_true_eq]; exact h.2
    · exact rfl
  | fOff d | dOff d | pOff d =>
    cases d <;> dsimp only [widenVal] <;> simp [valLe]
  | sOff d | tOff d =>
    cases d with
    | zero => cases isScr <;> rfl
    | succ _ => exact rfl
  | aOff d =>
    cases d with
    | zero => cases isScr <;> cases isXA <;> cases keepXA <;> rfl
    | succ d' =>
      cases d' with
      | zero => cases isScr <;> cases isXA <;> cases keepXA <;> rfl
      | succ _ => exact rfl
  | sSave => cases isScr <;> rfl
  | _ => exact rfl

private theorem dcLe_refl (a : DCSt) : dcLe a a = true := by
  simp only [dcLe, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨le_rfl, le_rfl⟩, le_rfl⟩, V16.all2_of_get fun _ => valLe_refl _⟩, V16.all2_of_get fun _ => valLe_refl _⟩

private theorem dcLe_trans {a b c : DCSt} (h1 : dcLe a b = true) (h2 : dcLe b c = true) :
    dcLe a c = true := by
  simp only [dcLe, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  exact ⟨⟨⟨⟨le_trans h1.1.1.1.1 h2.1.1.1.1, le_trans h1.1.1.1.2 h2.1.1.1.2⟩,
    le_trans h1.1.1.2 h2.1.1.2⟩,
    V16.all2_of_get fun i => valLe_trans (V16.all2_get h1.1.2 i) (V16.all2_get h2.1.2 i)⟩,
    V16.all2_of_get fun k => valLe_trans (V16.all2_get h1.2 k) (V16.all2_get h2.2 k)⟩

private theorem dcLe_join_left (a b : DCSt) : dcLe a (dcJoin a b) = true := by
  simp only [dcLe, Bool.and_eq_true, decide_eq_true_eq]
  dsimp only [dcJoin]
  exact ⟨⟨⟨⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩, Nat.le_max_left _ _⟩,
    V16.all2_of_get fun i => by rw [V16.get_map2]; exact valLe_join_left _ _⟩,
    V16.all2_of_get fun k => by rw [V16.get_map2]; exact valLe_join_left _ _⟩

private theorem dcLe_join_right (a b : DCSt) : dcLe b (dcJoin a b) = true := by
  simp only [dcLe, Bool.and_eq_true, decide_eq_true_eq]
  dsimp only [dcJoin]
  exact ⟨⟨⟨⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩, Nat.le_max_right _ _⟩,
    V16.all2_of_get fun i => by rw [V16.get_map2]; exact valLe_join_right _ _⟩,
    V16.all2_of_get fun k => by rw [V16.get_map2]; exact valLe_join_right _ _⟩

private theorem dcLe_widenSt (hdrP : Nat) (keepXA : Bool) (st : DCSt) :
    dcLe st (widenSt hdrP keepXA st) = true := by
  simp only [dcLe, Bool.and_eq_true, decide_eq_true_eq]
  dsimp only [widenSt]
  exact ⟨⟨⟨⟨Nat.le_max_left _ _, le_rfl⟩, le_rfl⟩,
    V16.all2_of_get fun i => by rw [V16.get_ofFn]; exact valLe_widen _ _ _ _ _⟩,
    V16.all2_of_get fun k => by rw [V16.get_ofFn]; exact valLe_widen _ _ _ _ _⟩

private theorem popPend_spec (pc : Nat) :
    ∀ (pend : List (Nat × DCSt)) (cur : Option DCSt) (acc : List (Nat × DCSt)),
      let r := popPend pc pend cur acc
      (∀ s, cur = some s → ∃ s', r.1 = some s' ∧ dcLe s s' = true) ∧
      (∀ t s, (t, s) ∈ pend →
        if t = pc then ∃ s', r.1 = some s' ∧ dcLe s s' = true else (t, s) ∈ r.2) ∧
      (∀ t s, (t, s) ∈ acc → (t, s) ∈ r.2) ∧
      (∀ t s, (t, s) ∈ r.2 → (t, s) ∈ acc ∨ (t ≠ pc ∧ (t, s) ∈ pend))
  | [], cur, acc =>
    ⟨fun s hs => ⟨s, hs, dcLe_refl s⟩, fun _ _ h => by simp at h,
     fun _ _ h => h, fun _ _ h => Or.inl h⟩
  | (t0, s0) :: rest, cur, acc => by
    dsimp only [popPend]
    by_cases ht : t0 = pc
    · subst ht; simp only [beq_self_eq_true, ↓reduceIte]
      cases cur with
      | none =>
        obtain ⟨h1, h2, h3, h4⟩ := popPend_spec t0 rest (some s0) acc
        refine ⟨fun _ h => (nomatch h), fun t s hm => ?_, h3, fun t s hm => ?_⟩
        · rcases List.mem_cons.mp hm with heq | hm'
          · injection heq with ht' hs'; subst ht' hs'; simp only [↓reduceIte]; exact h1 s rfl
          · exact h2 t s hm'
        · rcases h4 t s hm with ha | ⟨hne, hr⟩
          · exact Or.inl ha
          · exact Or.inr ⟨hne, List.mem_cons_of_mem _ hr⟩
      | some c =>
        obtain ⟨h1, h2, h3, h4⟩ := popPend_spec t0 rest (some (dcJoin c s0)) acc
        refine ⟨fun s hs => ?_, fun t s hm => ?_, h3, fun t s hm => ?_⟩
        · injection hs with hsc; subst hsc
          obtain ⟨s', hs', hle⟩ := h1 _ rfl
          exact ⟨s', hs', dcLe_trans (dcLe_join_left _ _) hle⟩
        · rcases List.mem_cons.mp hm with heq | hm'
          · injection heq with ht' hs'; subst ht' hs'; simp only [↓reduceIte]
            obtain ⟨s', hs', hle⟩ := h1 _ rfl
            exact ⟨s', hs', dcLe_trans (dcLe_join_right _ _) hle⟩
          · exact h2 t s hm'
        · rcases h4 t s hm with ha | ⟨hne, hr⟩
          · exact Or.inl ha
          · exact Or.inr ⟨hne, List.mem_cons_of_mem _ hr⟩
    · have hbeq : (t0 == pc) = false := beq_false_of_ne ht
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := popPend_spec pc rest cur ((t0, s0) :: acc)
      refine ⟨h1, fun t s hm => ?_, fun t s hm => h3 t s (List.mem_cons_of_mem _ hm), fun t s hm => ?_⟩
      · rcases List.mem_cons.mp hm with heq | hm'
        · injection heq with ht' hs'; subst ht' hs'; simp only [ht, ↓reduceIte]; exact h3 _ _ List.mem_cons_self
        · exact h2 t s hm'
      · rcases h4 t s hm with ha | ⟨hne, hr⟩
        · rcases List.mem_cons.mp ha with heq | ha'
          · injection heq with ht' hs'; subst ht' hs'; exact Or.inr ⟨ht, List.mem_cons_self⟩
          · exact Or.inl ha'
        · exact Or.inr ⟨hne, List.mem_cons_of_mem _ hr⟩

private theorem addPend_spec (t : Nat) (s : DCSt) :
    ∀ (pend : List (Nat × DCSt)),
      (∃ s', (t, s') ∈ addPend t s pend ∧ dcLe s s' = true) ∧
      (∀ t0 s0, (t0, s0) ∈ pend → ∃ s', (t0, s') ∈ addPend t s pend ∧ dcLe s0 s' = true) ∧
      (∀ t0 s0, (t0, s0) ∈ addPend t s pend → t0 = t ∨ ∃ s1, (t0, s1) ∈ pend)
  | [] => ⟨⟨s, List.mem_cons_self, dcLe_refl s⟩, fun _ _ h => by simp at h,
           fun _ _ hm => by obtain ⟨rfl, rfl⟩ := List.mem_singleton.mp hm; exact Or.inl rfl⟩
  | (t1, s1) :: rest => by
    dsimp only [addPend]
    by_cases ht : t1 = t
    · subst ht; simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨⟨dcJoin s1 s, List.mem_cons_self, dcLe_join_right _ _⟩, fun t0 s0 hm => ?_, fun t0 s0 hm => ?_⟩
      · rcases List.mem_cons.mp hm with heq | hm'
        · injection heq with ht' hs'; subst ht' hs'; exact ⟨dcJoin s0 s, List.mem_cons_self, dcLe_join_left _ _⟩
        · exact ⟨s0, List.mem_cons_of_mem _ hm', dcLe_refl _⟩
      · rcases List.mem_cons.mp hm with heq | hm'
        · injection heq with ht' _; exact Or.inl ht'
        · exact Or.inr ⟨s0, List.mem_cons_of_mem _ hm'⟩
    · have hbeq : (t1 == t) = false := beq_false_of_ne ht
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := addPend_spec t s rest
      refine ⟨let ⟨s', hm, hle⟩ := h1; ⟨s', List.mem_cons_of_mem _ hm, hle⟩, fun t0 s0 hm => ?_, fun t0 s0 hm => ?_⟩
      · rcases List.mem_cons.mp hm with heq | hm'
        · injection heq with ht' hs'; subst ht' hs'; exact ⟨s0, List.mem_cons_self, dcLe_refl _⟩
        · obtain ⟨s', hm'', hle⟩ := h2 t0 s0 hm'; exact ⟨s', List.mem_cons_of_mem _ hm'', hle⟩
      · rcases List.mem_cons.mp hm with heq | hm'
        · injection heq with ht' hs'; subst ht' hs'; exact Or.inr ⟨s0, List.mem_cons_self⟩
        · rcases h3 t0 s0 hm' with h | ⟨s2, hs2⟩
          · exact Or.inl h
          · exact Or.inr ⟨s2, List.mem_cons_of_mem _ hs2⟩

private theorem findHdr_mem {t : Nat} {s : DCSt} :
    ∀ {hdrs : List (Nat × DCSt)}, findHdr t hdrs = some s → (t, s) ∈ hdrs
  | [], h => nomatch h
  | (t0, s0) :: rest, h => by
    dsimp only [findHdr] at h
    by_cases ht : t0 = t
    · subst ht; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h; exact List.mem_cons_self
    · rw [beq_false_of_ne ht] at h; exact List.mem_cons_of_mem _ (findHdr_mem h)

private theorem foldl_dcStepEdge_sound (S : DCSpec) (hi pc : Nat) (hdrs : List (Nat × DCSt)) :
    ∀ (es : List (Nat × DCSt)) (ok0 : Bool) (nc0 : Option DCSt) (p0 : List (Nat × DCSt)),
      (∀ t s, (t, s) ∈ p0 → pc + 1 ≤ t ∧ t ≤ hi) →
      let r := es.foldl (dcStepEdge S hi pc hdrs) (ok0, nc0, p0)
      r.1 = true →
      ok0 = true ∧
      (∀ s, nc0 = some s → ∃ s', r.2.1 = some s' ∧ dcLe s s' = true) ∧
      (∀ t s, (t, s) ∈ p0 → ∃ s', (t, s') ∈ r.2.2 ∧ dcLe s s' = true) ∧
      (∀ t s, (t, s) ∈ r.2.2 → pc + 1 ≤ t ∧ t ≤ hi) ∧
      (∀ e ∈ es,
        if e.1 = hi then dcPostOk S e.2 = true
        else if e.1 = pc + 1 then ∃ s', r.2.1 = some s' ∧ dcLe e.2 s' = true
        else if pc + 1 < e.1 then e.1 < hi ∧ ∃ s', (e.1, s') ∈ r.2.2 ∧ dcLe e.2 s' = true
        else ∃ hst, (e.1, hst) ∈ hdrs ∧ dcLe e.2 hst = true)
  | [], ok0, nc0, p0, hp0, hok =>
    ⟨hok, fun s hs => ⟨s, hs, dcLe_refl s⟩, fun t s hm => ⟨s, hm, dcLe_refl s⟩, hp0,
     fun _ h => by simp at h⟩
  | e :: rest, ok0, nc0, p0, hp0, hok => by
    have hfalse : ∀ (l : List (Nat × DCSt)) nc p, (l.foldl (dcStepEdge S hi pc hdrs) (false, nc, p)).1 = false := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons _ _ ih => intro _ _; exact ih _ _
    have hok0 : ok0 = true := by
      cases ok0 with
      | true => rfl
      | false =>
        have hstep : dcStepEdge S hi pc hdrs (false, nc0, p0) e = (false, none, []) := rfl
        dsimp only [List.foldl] at hok; rw [hstep, hfalse] at hok; cases hok
    subst hok0
    dsimp only [List.foldl] at hok ⊢
    simp only [dcStepEdge, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases hehi : e.1 = hi
    · simp only [beq_iff_eq.mpr hehi, ↓reduceIte] at hok ⊢
      obtain ⟨hpost, hnc, hp, hpbd, hrest⟩ := foldl_dcStepEdge_sound S hi pc hdrs rest (dcPostOk S e.2) nc0 p0 hp0 hok
      refine ⟨trivial, hnc, hp, hpbd, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with heq | hx'
      · rw [heq]; simp only [hehi, ↓reduceIte]; exact hpost
      · exact hrest x hx'
    · simp only [beq_false_of_ne hehi, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      by_cases hesucc : e.1 = pc + 1
      · simp only [beq_iff_eq.mpr hesucc, ↓reduceIte] at hok ⊢
        let nc1 := match nc0 with | none => some e.2 | some c => some (dcJoin c e.2)
        obtain ⟨_, hnc, hp, hpbd, hrest⟩ := foldl_dcStepEdge_sound S hi pc hdrs rest true nc1 p0 hp0 hok
        refine ⟨trivial, fun s hs => ?_, hp, hpbd, fun x hx => ?_⟩
        · have hnc1 : nc1 = some (dcJoin s e.2) := by simp [nc1, hs]
          obtain ⟨s', hs', hle⟩ := hnc _ hnc1
          exact ⟨s', hs', dcLe_trans (dcLe_join_left _ _) hle⟩
        · rcases List.mem_cons.mp hx with heq | hx'
          · rw [heq]; simp only [hehi, ↓reduceIte]; simp only [hesucc, ↓reduceIte]
            cases nc0 with
            | none => exact hnc e.2 rfl
            | some c =>
              obtain ⟨s', hs', hle⟩ := hnc _ rfl
              exact ⟨s', hs', dcLe_trans (dcLe_join_right _ _) hle⟩
          · exact hrest x hx'
      · simp only [beq_false_of_ne hesucc, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        by_cases hfwd : pc + 1 < e.1
        · simp only [hfwd, ↓reduceIte] at hok ⊢
          have he_lt : e.1 < hi := by
            by_cases hlt : e.1 < hi
            · exact hlt
            · have hf : decide (e.1 < hi) = false := decide_eq_false hlt
              simp only [hf] at hok; rw [hfalse] at hok; cases hok
          obtain ⟨ha1, ha2, ha3⟩ := addPend_spec e.1 e.2 p0
          have hp1_bd : ∀ t s, (t, s) ∈ addPend e.1 e.2 p0 → pc + 1 ≤ t ∧ t ≤ hi := fun t s hm =>
            (ha3 t s hm).elim (fun h => by omega) (fun ⟨s1, hs1⟩ => hp0 t s1 hs1)
          obtain ⟨_, hnc, hp, hpbd, hrest⟩ := foldl_dcStepEdge_sound S hi pc hdrs rest (decide (e.1 < hi)) nc0 (addPend e.1 e.2 p0) hp1_bd hok
          refine ⟨trivial, hnc, fun t s hm => ?_, hpbd, fun x hx => ?_⟩
          · obtain ⟨s1, hm1, hle1⟩ := ha2 t s hm
            obtain ⟨s2, hm2, hle2⟩ := hp t s1 hm1
            exact ⟨s2, hm2, dcLe_trans hle1 hle2⟩
          · rcases List.mem_cons.mp hx with heq | hx'
            · rw [heq]; simp only [hehi, hesucc, hfwd, ↓reduceIte]
              obtain ⟨s1, hm1, hle1⟩ := ha1
              obtain ⟨s2, hm2, hle2⟩ := hp e.1 s1 hm1
              exact ⟨he_lt, s2, hm2, dcLe_trans hle1 hle2⟩
            · exact hrest x hx'
        · simp only [hfwd, ↓reduceIte] at hok ⊢
          cases hfh : findHdr e.1 hdrs with
          | none =>
            simp only [hfh] at hok; rw [hfalse] at hok; cases hok
          | some hst =>
            simp only [hfh] at hok ⊢
            obtain ⟨hle, hnc, hp, hpbd, hrest⟩ := foldl_dcStepEdge_sound S hi pc hdrs rest (dcLe e.2 hst) nc0 p0 hp0 hok
            refine ⟨trivial, hnc, hp, hpbd, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with heq | hx'
            · rw [heq]; simp only [hehi, hesucc, hfwd, ↓reduceIte]; exact ⟨hst, findHdr_mem hfh, hle⟩
            · exact hrest x hx'

private def DCMapOk (S : DCSpec) (hi : Nat) (M : Nat → Option DCSt) (pc0 : Nat)
    (cs : List (RAMInstr numRegs)) : Prop :=
  ∀ (k : Nat) (hk : k < cs.length) (st : DCSt), M (pc0 + k) = some st →
    st.pSlack ≤ S.maxPSlack ∧ st.sSlack ≤ S.maxSSlack ∧ st.tSlack ≤ S.maxTSlack ∧
    ∃ nxts, dcStep S hi (pc0 + k) st cs[k] = some nxts ∧
      ∀ e ∈ nxts,
        if e.1 = hi then ∃ st', dcPostOk S st' = true ∧ dcLe e.2 st' = true
        else e.1 < hi ∧ ∃ stN, M e.1 = some stN ∧ dcLe e.2 stN = true

private theorem dcSinglePassAux_sound (S : DCSpec) (hi : Nat) (backTgts : List Nat) (keepXA : Nat → Bool) :
    ∀ (pc : Nat) (cs : List (RAMInstr numRegs)) (cur : Option DCSt)
      (pend hdrs : List (Nat × DCSt)) (M0 : Nat → Option DCSt),
      pc + cs.length = hi →
      (∀ t s, (t, s) ∈ pend → pc ≤ t ∧ t ≤ hi) →
      (∀ t s, (t, s) ∈ hdrs → t < pc ∧ M0 t = some s) →
      dcSinglePassAux S hi backTgts keepXA pc cs cur pend hdrs = true →
      ∃ M : Nat → Option DCSt,
        (∀ k < pc, M k = M0 k) ∧
        (∀ s, cur = some s → if pc = hi then ∃ st', dcPostOk S st' = true ∧ dcLe s st' = true
                             else ∃ st, M pc = some st ∧ dcLe s st = true) ∧
        (∀ t s, (t, s) ∈ pend → if t = hi then ∃ st', dcPostOk S st' = true ∧ dcLe s st' = true
                                else ∃ st, M t = some st ∧ dcLe s st = true) ∧
        DCMapOk S hi M pc cs
  | pc, [], cur, pend, _, M0, hhi, _, _, hchk => by
    simp only [List.length_nil, Nat.add_zero] at hhi; subst hhi
    simp only [dcSinglePassAux, Bool.and_eq_true] at hchk
    obtain ⟨h1, h2, _, _⟩ := popPend_spec pc pend cur []
    set r := popPend pc pend cur []
    obtain ⟨hempty, hpost⟩ := hchk
    refine ⟨M0, fun _ _ => rfl, fun s hs => ?_, fun t s hm => ?_, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    · simp only [↓reduceIte]
      obtain ⟨s', hs', hle⟩ := h1 s hs
      rw [hs'] at hpost; exact ⟨s', hpost, hle⟩
    · have ht := h2 t s hm
      by_cases he : t = pc
      · simp only [he, ↓reduceIte] at ht ⊢
        obtain ⟨s', hs', hle⟩ := ht
        rw [hs'] at hpost; exact ⟨s', hpost, hle⟩
      · simp only [he, ↓reduceIte] at ht
        have : r.2 = [] := List.isEmpty_iff.mp hempty
        rw [this] at ht; simp at ht
  | pc, i :: rest, cur, pend, hdrs, M0, hhi, hpend, hhdrs, hchk => by
    simp only [List.length_cons] at hhi
    dsimp only [dcSinglePassAux] at hchk
    obtain ⟨hp1, hp2, _, hp4⟩ := popPend_spec pc pend cur []
    set r := popPend pc pend cur []
    have hr2_bd : ∀ t s, (t, s) ∈ r.2 → pc + 1 ≤ t ∧ t ≤ hi := fun t s hm => by
      rcases hp4 t s hm with ha | ⟨hne, hmem⟩
      · simp at ha
      · have := hpend t s hmem; omega
    cases hcur0 : r.1 with
    | none =>
      rw [hcur0] at hchk
      let M1 := Function.update M0 pc none
      have hhdrs1 : ∀ t s, (t, s) ∈ hdrs → t < pc + 1 ∧ M1 t = some s := fun t s hm => by
        obtain ⟨hlt, heq⟩ := hhdrs t s hm
        exact ⟨by omega, by simp [M1, Function.update_of_ne (by omega : t ≠ pc), heq]⟩
      obtain ⟨M, hM_lt, _, hM_pend, hM_ok⟩ :=
        dcSinglePassAux_sound S hi backTgts keepXA (pc + 1) rest none r.2 hdrs M1 (by omega) hr2_bd hhdrs1 hchk
      refine ⟨M, fun k hk => (hM_lt k (by omega)).trans (by simp [M1, Function.update_of_ne (by omega : k ≠ pc)]),
        ?_, ?_, ?_⟩
      · intro s hs; obtain ⟨s', hs', _⟩ := hp1 s hs; rw [hcur0] at hs'; cases hs'
      · intro t s hm
        have h2 := hp2 t s hm
        by_cases ht : t = pc
        · simp only [ht, ↓reduceIte] at h2; obtain ⟨s', hs', _⟩ := h2; rw [hcur0] at hs'; cases hs'
        · simp only [ht, ↓reduceIte] at h2; exact hM_pend t s h2
      · intro k hk st hMst
        cases k with
        | zero =>
          rw [Nat.add_zero] at hMst
          have hnone : M pc = none := (hM_lt pc (by omega)).trans (by simp [M1])
          rw [hnone] at hMst; cases hMst
        | succ k' =>
          have heq : pc + (k' + 1) = (pc + 1) + k' := by omega
          simpa only [heq, List.getElem_cons_succ] using hM_ok k' (Nat.lt_of_succ_lt_succ hk) st (by simpa only [heq] using hMst)
    | some st0 =>
      rw [hcur0] at hchk; dsimp only at hchk
      set st := (if backTgts.contains pc then (widenSt S.hdrPSlack (keepXA pc) st0, (pc, widenSt S.hdrPSlack (keepXA pc) st0) :: hdrs) else (st0, hdrs)).1
      set hdrs1 := (if backTgts.contains pc then (widenSt S.hdrPSlack (keepXA pc) st0, (pc, widenSt S.hdrPSlack (keepXA pc) st0) :: hdrs) else (st0, hdrs)).2
      have hst_le : dcLe st0 st = true := by
        dsimp only [st]; split
        · exact dcLe_widenSt _ _ _
        · exact dcLe_refl _
      split at hchk
      · rename_i hslk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hslk
        cases hstep : dcStep S hi pc st i with
        | none => rw [hstep] at hchk; cases hchk
        | some nxts =>
          rw [hstep] at hchk; dsimp only at hchk
          set rf := nxts.foldl (dcStepEdge S hi pc hdrs1) (true, none, r.2)
          split at hchk
          · rename_i hrf_ok
            obtain ⟨_, _, hfp, hfp_bd, hfe⟩ := foldl_dcStepEdge_sound S hi pc hdrs1 nxts true none r.2 hr2_bd hrf_ok
            let M1 := Function.update M0 pc (some st)
            have hhdrs1 : ∀ t s, (t, s) ∈ hdrs1 → t < pc + 1 ∧ M1 t = some s := fun t s hm => by
              dsimp only [hdrs1] at hm; split at hm
              · rename_i hb
                rcases List.mem_cons.mp hm with heq | hm'
                · injection heq with ht hs; subst ht hs
                  exact ⟨by omega, by simp only [M1, Function.update_self, st, hb, ↓reduceIte]⟩
                · obtain ⟨hlt, heq⟩ := hhdrs t s hm'
                  exact ⟨by omega, by simp [M1, Function.update_of_ne (by omega : t ≠ pc), heq]⟩
              · obtain ⟨hlt, heq⟩ := hhdrs t s hm
                exact ⟨by omega, by simp [M1, Function.update_of_ne (by omega : t ≠ pc), heq]⟩
            obtain ⟨M, hM_lt, hM_cur, hM_pend, hM_ok⟩ :=
              dcSinglePassAux_sound S hi backTgts keepXA (pc + 1) rest rf.2.1 rf.2.2 hdrs1 M1 (by omega) hfp_bd hhdrs1 hchk
            have hM_pc : M pc = some st := (hM_lt pc (by omega)).trans (by simp [M1])
            refine ⟨M, fun k hk => (hM_lt k (by omega)).trans (by simp [M1, Function.update_of_ne (by omega : k ≠ pc)]),
              fun s hs => ?_, fun t s hm => ?_, fun k hk st' hMst' => ?_⟩
            · simp only [show pc ≠ hi by omega, ↓reduceIte]
              obtain ⟨s', hs', hle⟩ := hp1 s hs
              rw [hcur0] at hs'; injection hs' with hs''; subst hs''
              exact ⟨st, hM_pc, dcLe_trans hle hst_le⟩
            · have h2 := hp2 t s hm
              by_cases ht : t = pc
              · subst ht; simp only [show t ≠ hi by omega, ↓reduceIte]
                simp only [↓reduceIte] at h2; obtain ⟨s', hs', hle⟩ := h2
                rw [hcur0] at hs'; injection hs' with hs''; subst hs''
                exact ⟨st, hM_pc, dcLe_trans hle hst_le⟩
              · simp only [ht, ↓reduceIte] at h2
                obtain ⟨s1, hm1, hle1⟩ := hfp t s h2
                have hm2 := hM_pend t s1 hm1
                by_cases hthi : t = hi
                · simp only [hthi, ↓reduceIte] at hm2 ⊢; obtain ⟨st', hpo, hle2⟩ := hm2; exact ⟨st', hpo, dcLe_trans hle1 hle2⟩
                · simp only [hthi, ↓reduceIte] at hm2 ⊢; obtain ⟨st', hmt, hle2⟩ := hm2; exact ⟨st', hmt, dcLe_trans hle1 hle2⟩
            · cases k with
              | zero =>
                rw [Nat.add_zero] at hMst' ⊢; rw [hM_pc] at hMst'; injection hMst' with heq; subst heq
                refine ⟨hslk.1.1, hslk.1.2, hslk.2, nxts, hstep, fun e he => ?_⟩
                have hedge := hfe e he
                by_cases hehi : e.1 = hi
                · simp only [hehi, ↓reduceIte] at hedge ⊢; exact ⟨e.2, hedge, dcLe_refl _⟩
                · simp only [hehi, ↓reduceIte] at hedge ⊢
                  by_cases hesucc : e.1 = pc + 1
                  · simp only [hesucc, ↓reduceIte] at hedge
                    obtain ⟨s1, hs1, hle1⟩ := hedge
                    have hmc := hM_cur s1 hs1
                    simp only [show pc + 1 ≠ hi by omega, ↓reduceIte] at hmc
                    obtain ⟨stN, hmt, hle2⟩ := hmc
                    exact ⟨by omega, stN, by rw [hesucc]; exact hmt, dcLe_trans hle1 hle2⟩
                  · simp only [hesucc, ↓reduceIte] at hedge
                    by_cases hfwd : pc + 1 < e.1
                    · simp only [hfwd, ↓reduceIte] at hedge
                      obtain ⟨hlt, s1, hm1, hle1⟩ := hedge
                      have hmp := hM_pend e.1 s1 hm1
                      simp only [hehi, ↓reduceIte] at hmp
                      obtain ⟨stN, hmt, hle2⟩ := hmp
                      exact ⟨hlt, stN, hmt, dcLe_trans hle1 hle2⟩
                    · simp only [hfwd, ↓reduceIte] at hedge
                      obtain ⟨hst, hmh, hle1⟩ := hedge
                      obtain ⟨hlt, hme⟩ := hhdrs1 e.1 hst hmh
                      exact ⟨by omega, hst, (hM_lt e.1 hlt).trans hme, hle1⟩
              | succ k' =>
                have heq : pc + (k' + 1) = (pc + 1) + k' := by omega
                simpa only [heq, List.getElem_cons_succ] using hM_ok k' (Nat.lt_of_succ_lt_succ hk) st' (by simpa only [heq] using hMst')
          · cases hchk
      · cases hchk

/-- **Master Soundness Theorem (`dcCheck_mono`)**:
A single `by decide` check of `dcCheck S code0 keepXA = true` yields a full `MonoPT` proof preserving
`keep` registers, low memory `< hp`, read-only scratch slots, dual bit-stream bounds, and exit
postcondition `S.postReq`! -/
theorem dcCheck_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w hp dVal P0 aMax S0 t0 o len : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (S : DCSpec) (code0 : List (RAMInstr numRegs)) (B : RAMCfg numRegs → Nat)
    (keepXA : Nat → Bool := fun _ => true)
    (hb : BlockAt p o (shiftCode o code0)) (hlen : code0.length = len)
    (hchk : dcCheck S code0 keepXA = true)
    (hB_mono : ∀ c c', c.time ≤ c'.time → B c ≤ B c')
    (hD_ge : S.useD = true → hp + 16 ≤ dVal)
    (hFB : ∀ c, t0 ≤ c.time → hp + 15 < B c)
    (hDB : S.useD = true → ∀ c, t0 ≤ c.time →
      dVal + (P0 + S.rateP * (c.time - t0) + S.maxPSlack) / w + 1 < B c)
    (hAB : ∀ c, t0 ≤ c.time → aMax + 2 < B c)
    (hSB : ∀ c, t0 ≤ c.time →
      aMax + (S0 + S.rateS * (c.time - t0) + S.maxSSlack) / w + 2 < B c)
    (hTB : S.useT = true → ∀ c, t0 ≤ c.time →
      hp + 16 + (c.time - t0) + S.maxTSlack + 2 < B c) :
    MonoPT (spec := spec) w M p o len
      (fun c => DCStSat S w hp dVal P0 aMax S0 t0 c c S.init)
      (fun c c' =>
        (∃ st', st'.pSlack ≤ S.postPSlack ∧ st'.sSlack ≤ S.postSSlack ∧ st'.tSlack ≤ S.postTSlack ∧
          S.postReq st' = true ∧ DCStSat S w hp dVal P0 aMax S0 t0 c c' st') ∧
        B c ≤ B c')
      B := by
  subst hlen
  simp only [dcCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hpos, hpass⟩ := hchk
  obtain ⟨tbl, _, hinit_fn, _, hmap⟩ :=
    dcSinglePassAux_sound S code0.length (collectBackTgts 0 code0 []) keepXA 0 code0 (some S.init) [] []
      (fun _ => none) (Nat.zero_add _) (fun _ _ h => by simp at h) (fun _ _ h => by simp at h) hpass
  have hinit0 := hinit_fn S.init rfl
  simp only [show (0 : Nat) ≠ code0.length by omega, ↓reduceIte] at hinit0
  obtain ⟨st0, h0, hinit⟩ := hinit0
  intro T c0 c_end hpc0 hI0 hc_end
  suffices hmain : ∀ (c : RAMCfg numRegs),
      o ≤ c.pc → c.pc ≤ o + code0.length →
      (c.pc = o + code0.length →
        ∃ st', st'.pSlack ≤ S.postPSlack ∧ st'.sSlack ≤ S.postSSlack ∧ st'.tSlack ≤ S.postTSlack ∧
          S.postReq st' = true ∧ DCStSat S w hp dVal P0 aMax S0 t0 c0 c st') →
      (c.pc < o + code0.length →
        ∃ st, tbl (c.pc - o) = some st ∧ DCStSat S w hp dVal P0 aMax S0 t0 c0 c st) →
      ∀ c', some c' ∈ support (runIn (spec := spec) w M p o (o + code0.length) T c) →
      c'.pc = o + code0.length ∧
      (∃ st', st'.pSlack ≤ S.postPSlack ∧ st'.sSlack ≤ S.postSSlack ∧ st'.tSlack ≤ S.postTSlack ∧
        S.postReq st' = true ∧ DCStSat S w hp dVal P0 aMax S0 t0 c0 c' st') ∧
      B c ≤ B c' ∧ TouchedBelow (B c') c c' by
    have hres := hmain c0 (by omega) (by omega) (fun h => absurd h (by omega))
      (fun _ => ⟨st0, by rw [show c0.pc - o = 0 by omega]; exact h0, dcLe_sound hinit hI0⟩)
      c_end hc_end
    exact ⟨hres.1, ⟨hres.2.1, hres.2.2.1⟩, hres.2.2.2⟩
  intro c hlo hhi hex hmid
  induction hrem : T - c.time using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    intro c' hc'
    by_cases hR : InR o (o + code0.length) c.pc
    · have hlt : c.pc < o + code0.length := by simp only [InR] at hR; omega
      have hkl : c.pc - o < code0.length := by omega
      obtain ⟨st, htbl, hsat⟩ := hmid hlt
      obtain ⟨hpS, hsS, htS, nxts, hst, hedges⟩ := hmap (c.pc - o) hkl st (by simpa using htbl)
      rw [Nat.zero_add] at hst
      have hi : p[c.pc]? = some (shiftInstr o code0[c.pc - o]) := by
        have h0' := hb (c.pc - o) (by simpa [shiftCode_length] using hkl)
        rw [show o + (c.pc - o) = c.pc by omega] at h0'
        rw [h0', List.getElem?_eq_getElem (by simpa [shiftCode_length] using hkl), shiftCode_getElem]
      have finishEdge : ∀ (e : Nat × DCSt) (c1 : RAMCfg numRegs),
          e ∈ nxts → c1.pc = o + e.1 → c1.time = c.time + 1 → c.time < T →
          DCStSat S w hp dVal P0 aMax S0 t0 c0 c1 e.2 →
          (∀ B1, B c1 ≤ B1 → TouchedBelow B1 c c1) →
          some c' ∈ support (runIn (spec := spec) w M p o (o + code0.length) T c1) →
          c'.pc = o + code0.length ∧
          (∃ st', st'.pSlack ≤ S.postPSlack ∧ st'.sSlack ≤ S.postSSlack ∧ st'.tSlack ≤ S.postTSlack ∧
            S.postReq st' = true ∧ DCStSat S w hp dVal P0 aMax S0 t0 c0 c' st') ∧
          B c ≤ B c' ∧ TouchedBelow (B c') c c' := by
        intro e c1 he hpc1 ht1 hT hsat1 htb1 hrun
        have hedge := hedges e he
        by_cases hdone : e.1 = code0.length
        · simp only [hdone, ↓reduceIte] at hedge
          obtain ⟨st', hpo, hle'⟩ := hedge
          simp only [dcPostOk, Bool.and_eq_true, decide_eq_true_eq] at hpo
          obtain ⟨⟨⟨hp', hs'⟩, ht'⟩, hreq'⟩ := hpo
          obtain ⟨hfin, hex', hB2, htb2⟩ := ih (T - c1.time) (by omega) c1 (by omega) (by omega)
            (fun _ => ⟨st', hp', hs', ht', hreq', dcLe_sound hle' hsat1⟩) (fun h => absurd h (by omega)) rfl c' hrun
          exact ⟨hfin, hex', le_trans (hB_mono c c1 (by omega)) hB2, (htb1 (B c') hB2).trans htb2⟩
        · simp only [hdone, ↓reduceIte] at hedge
          obtain ⟨he_lt, stN, hN, hleN⟩ := hedge
          obtain ⟨hfin, hex', hB2, htb2⟩ := ih (T - c1.time) (by omega) c1 (by omega) (by omega)
            (fun h => absurd h (by omega))
            (fun _ => ⟨stN, by rwa [show c1.pc - o = e.1 by omega], dcLe_sound hleN hsat1⟩) rfl c' hrun
          exact ⟨hfin, hex', le_trans (hB_mono c c1 (by omega)) hB2, (htb1 (B c') hB2).trans htb2⟩
      obtain ⟨ht0, hct, hHp, hW, hD, hkp, hlo, hfw, hRs, hSs⟩ := hsat
      have hsat' : DCStSat S w hp dVal P0 aMax S0 t0 c0 c st := ⟨ht0, hct, hHp, hW, hD, hkp, hlo, hfw, hRs, hSs⟩
      have hpSl' := slack_drain S.rateP c.time t0 st.pSlack ht0
      have hsSl' := slack_drain S.rateS c.time t0 st.sSlack ht0
      have htSl' : (c.time - t0) + st.tSlack ≤ (c.time + 1 - t0) + (st.tSlack - 1) := by omega
      set i0 := code0[c.pc - o]
      cases hi0 : i0 with
      | const d v =>
        rw [hi0] at hi hst; simp only [dcStep, Option.map_eq_some_iff] at hst
        obtain ⟨st1, hst1, rfl⟩ := hst
        obtain ⟨hT, _, hrun⟩ := runIn_simple_step_inv hR (by simpa [shiftInstr] using hi) rfl hc'
        exact finishEdge (c.pc - o + 1, st1) (exec (.const d v) c) (List.mem_singleton.mpr rfl)
          (by dsimp only [exec]; omega) rfl hT (dcStepAssign_sound hsat' (dv := .k v) rfl hst1 _ rfl rfl rfl)
          (fun _ _ => touchedBelow_eq rfl) hrun
      | copy d s =>
        rw [hi0] at hi hst; simp only [dcStep, Option.map_eq_some_iff] at hst
        obtain ⟨st1, hst1, rfl⟩ := hst
        obtain ⟨hT, _, hrun⟩ := runIn_simple_step_inv hR (by simpa [shiftInstr] using hi) rfl hc'
        exact finishEdge (c.pc - o + 1, st1) (exec (.copy d s) c) (List.mem_singleton.mpr rfl)
          (by dsimp only [exec]; omega) rfl hT (dcStepAssign_sound hsat' (hRs s) hst1 _ rfl rfl rfl)
          (fun _ _ => touchedBelow_eq rfl) hrun
      | bin op d a b =>
        rw [hi0] at hi hst; simp only [dcStep, Option.map_eq_some_iff] at hst
        obtain ⟨st1, hst1, rfl⟩ := hst
        obtain ⟨hT, _, hrun⟩ := runIn_simple_step_inv hR (by simpa [shiftInstr] using hi) rfl hc'
        exact finishEdge (c.pc - o + 1, st1) (exec (.bin op d a b) c) (List.mem_singleton.mpr rfl)
          (by dsimp only [exec]; omega) rfl hT
          (dcStepAssign_sound hsat' (dcEvalBin_sound (hRs a) (hRs b)) hst1 _ rfl rfl rfl)
          (fun _ _ => touchedBelow_eq rfl) hrun
      | load d a =>
        rw [hi0] at hi hst; dsimp only [dcStep] at hst
        split at hst
        · cases hst
        obtain ⟨hT, _, hrun⟩ := runIn_simple_step_inv hR (by simpa [shiftInstr] using hi) rfl hc'
        have ha_sat := hRs a
        cases hra : st.regs.get a <;> simp only [hra] at hst ha_sat <;> try cases hst
        · rename_i off; split at hst
          · rename_i hoff; simp only [Option.map_eq_some_iff] at hst; obtain ⟨st1, hst1, rfl⟩ := hst
            have hv : dcValSat S w hp dVal aMax S0 t0 c st (c.data.mem (c.data.regs a)) (st.scr.get ⟨off, hoff⟩) := by
              rw [ha_sat.2]; exact hSs ⟨off, hoff⟩
            exact finishEdge (c.pc - o + 1, st1) (exec (.load d a) c) (List.mem_singleton.mpr rfl)
              (by dsimp only [exec]; omega) rfl hT (dcStepAssign_sound hsat' hv hst1 _ rfl rfl rfl)
              (fun B1 hB1 => touchedBelow_insert rfl (by have := hFB (exec (.load d a) c) (by dsimp only [exec]; omega); dsimp only [dcValSat] at ha_sat; omega)) hrun
          · cases hst
        · rename_i off; split at hst
          · rename_i hoff; simp only [Bool.and_eq_true, decide_eq_true_eq] at hoff
            simp only [Option.map_eq_some_iff] at hst; obtain ⟨st1, hst1, rfl⟩ := hst
            exact finishEdge (c.pc - o + 1, st1) (exec (.load d a) c) (List.mem_singleton.mpr rfl)
              (by dsimp only [exec]; omega) rfl hT (dcStepAssign_sound hsat' (dv := .top) trivial hst1 _ rfl rfl rfl)
              (fun B1 hB1 => touchedBelow_insert rfl (by
                have hP := (hD hoff.1).2
                have hdiv : c.data.regs xP / w ≤ (P0 + S.rateP * (c.time - t0) + S.maxPSlack) / w :=
                  Nat.div_le_div_right (by omega)
                have := hDB hoff.1 c ht0; have := hB_mono c (exec (.load d a) c) (Nat.le_succ _)
                dsimp only [dcValSat] at ha_sat; omega)) hrun
          · cases hst
        · rename_i off; split at hst
          · rename_i hoff
            simp only [Option.map_eq_some_iff] at hst; obtain ⟨st1, hst1, rfl⟩ := hst
            exact finishEdge (c.pc - o + 1, st1) (exec (.load d a) c) (List.mem_singleton.mpr rfl)
              (by dsimp only [exec]; omega) rfl hT (dcStepAssign_sound hsat' (dv := .top) trivial hst1 _ rfl rfl rfl)
              (fun B1 hB1 => touchedBelow_insert rfl (by
                have := hAB (exec (.load d a) c) (by dsimp only [exec]; omega)
                dsimp only [dcValSat] at ha_sat; omega)) hrun
          · cases hst
        · rename_i off; split at hst
          · rename_i hoff
            simp only [Option.map_eq_some_iff] at hst; obtain ⟨st1, hst1, rfl⟩ := hst
            exact finishEdge (c.pc - o + 1, st1) (exec (.load d a) c) (List.mem_singleton.mpr rfl)
              (by dsimp only [exec]; omega) rfl hT (dcStepAssign_sound hsat' (dv := .top) trivial hst1 _ rfl rfl rfl)
              (fun B1 hB1 => touchedBelow_insert rfl (by
                dsimp only [dcValSat] at ha_sat
                have hdiv : c.data.regs xS / w ≤ (S0 + S.rateS * (c.time - t0) + S.maxSSlack) / w :=
                  Nat.div_le_div_right (by have := ha_sat.2; omega)
                have := hSB c ht0; have := hB_mono c (exec (.load d a) c) (Nat.le_succ _)
                have := ha_sat.1; omega)) hrun
          · cases hst
        · rename_i off; split at hst
          · rename_i hoff; simp only [Bool.and_eq_true, decide_eq_true_eq] at hoff
            simp only [Option.map_eq_some_iff] at hst; obtain ⟨st1, hst1, rfl⟩ := hst
            exact finishEdge (c.pc - o + 1, st1) (exec (.load d a) c) (List.mem_singleton.mpr rfl)
              (by dsimp only [exec]; omega) rfl hT (dcStepAssign_sound hsat' (dv := .top) trivial hst1 _ rfl rfl rfl)
              (fun B1 hB1 => touchedBelow_insert rfl (by
                have := hTB hoff.1 c ht0; have := hB_mono c (exec (.load d a) c) (Nat.le_succ _)
                dsimp only [dcValSat] at ha_sat; omega)) hrun
          · cases hst
      | store a v =>
        rw [hi0] at hi hst; dsimp only [dcStep] at hst
        obtain ⟨hT, _, hrun⟩ := runIn_simple_step_inv hR (by simpa [shiftInstr] using hi) rfl hc'
        have ha_sat := hRs a
        cases hra : st.regs.get a <;> simp only [hra] at hst ha_sat <;> try cases hst
        · rename_i off; split at hst
          · rename_i hoff; split at hst
            · rename_i hallow
              dsimp only [dcValSat] at ha_sat
              have hne_lo : ∀ z < hp, z ≠ c.data.regs a := fun z hz => by omega
              have hne_fw : ∀ k : Fin numRegs, S.allowFWr k = false → hp + k.val ≠ c.data.regs a :=
                fun k hk e => by
                  have hk' : k = ⟨off, hoff⟩ := Fin.ext (show k.val = off by omega)
                  rw [hk', hallow] at hk; cases hk
              have hv_sat := hRs v
              have htb_f : ∀ B1, B (exec (.store a v) c) ≤ B1 → TouchedBelow B1 c (exec (.store a v) c) :=
                fun B1 hB1 => touchedBelow_insert rfl (by
                  have := hFB (exec (.store a v) c) (by dsimp only [exec]; omega); omega)
              cases hrv : st.regs.get v
              all_goals simp only [hrv] at hst hv_sat
              all_goals try (
                injection hst with hnxts; subst hnxts
                let st1 : DCSt := ⟨st.regs, st.scr.set ⟨off, hoff⟩ (st.regs.get v),
                  st.pSlack - S.rateP, st.sSlack - S.rateS, st.tSlack - 1⟩
                exact finishEdge (c.pc - o + 1, st1) (exec (.store a v) c) (by simp [st1, hrv])
                  (by dsimp only [exec]; omega) rfl hT
                  ⟨by dsimp only [exec]; omega, by dsimp only [exec]; omega, hHp, hW,
                   fun h => ⟨(hD h).1, by have := (hD h).2; dsimp only [exec, st1]; omega⟩,
                   hkp,
                   fun z hz => by dsimp only [exec]; rw [Function.update_of_ne (hne_lo z hz)]; exact hlo z hz,
                   fun k hk => by dsimp only [exec]; rw [Function.update_of_ne (hne_fw k hk)]; exact hfw k hk,
                   fun i => dcValSat_step_time (c := c) (c' := exec (.store a v) c) (st := st) (st' := st1) (fun _ => rfl) rfl hsSl' htSl' (hRs i),
                   fun k => by
                     by_cases hk : k = ⟨off, hoff⟩
                     · subst hk; dsimp only [st1]; rw [V16.get_set_self, hrv]; dsimp only [exec]; rw [ha_sat.2, Function.update_self]
                       exact dcValSat_step_time (c := c) (c' := exec (.store a v) c) (st := st) (st' := st1) (fun _ => rfl) rfl hsSl' htSl' hv_sat
                     · dsimp only [st1]; rw [V16.get_set_ne _ _ _ _ hk]; dsimp only [exec]
                       rw [Function.update_of_ne (fun e => hk (Fin.ext (show k.val = off by omega)))]
                       exact dcValSat_step_time (c := c) (c' := exec (.store a v) c) (st := st) (st' := st1) (fun _ => rfl) rfl hsSl' htSl' (hSs k)⟩
                  htb_f hrun)
              · rename_i dt; split at hst
                · rename_i htok; simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
                  injection hst with hnxts; subst hnxts
                  have htSl2 : (c.time - t0) + st.tSlack ≤ (c.time + 1 - t0) + ((st.tSlack + dt) - 1) := by omega
                  exact finishEdge
                    (c.pc - o + 1, ⟨st.regs, st.scr.set ⟨off, hoff⟩ (.tOff 0), st.pSlack - S.rateP, st.sSlack - S.rateS, (st.tSlack + dt) - 1⟩)
                    (exec (.store a v) c) (List.mem_singleton.mpr rfl)
                    (by dsimp only [exec]; omega) rfl hT
                    ⟨by dsimp only [exec]; omega, by dsimp only [exec]; omega, hHp, hW,
                     fun h => ⟨(hD h).1, by have := (hD h).2; dsimp only [exec]; omega⟩,
                     hkp,
                     fun z hz => by dsimp only [exec]; rw [Function.update_of_ne (hne_lo z hz)]; exact hlo z hz,
                     fun k hk => by dsimp only [exec]; rw [Function.update_of_ne (hne_fw k hk)]; exact hfw k hk,
                     fun i => dcValSat_step_time (c := c) (c' := exec (.store a v) c) (st := st) (fun _ => rfl) rfl hsSl' htSl2 (hRs i),
                     fun k => by
                       by_cases hk : k = ⟨off, hoff⟩
                       · subst hk; rw [V16.get_set_self]; dsimp only [exec, dcValSat] at hv_sat ⊢
                         rw [ha_sat.2, Function.update_self]; exact ⟨hv_sat.1, hv_sat.2.1, by omega⟩
                       · rw [V16.get_set_ne _ _ _ _ hk]; dsimp only [exec]
                         rw [Function.update_of_ne (fun e => hk (Fin.ext (show k.val = off by omega)))]
                         exact dcValSat_step_time (c := c) (c' := exec (.store a v) c) (st := st) (fun _ => rfl) rfl hsSl' htSl2 (hSs k)⟩
                    htb_f hrun
                · cases hst
            · cases hst
          · cases hst
        · rename_i off; split at hst
          · rename_i hoff; simp only [Bool.and_eq_true, decide_eq_true_eq] at hoff
            injection hst with hnxts; subst hnxts
            dsimp only [dcValSat] at ha_sat
            have hdge := hD_ge hoff.1
            have hge16 : hp + 16 ≤ c.data.regs a := by rw [ha_sat.2]; exact Nat.le_trans hdge (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
            exact finishEdge (c.pc - o + 1, ⟨st.regs, st.scr, st.pSlack - S.rateP, st.sSlack - S.rateS, st.tSlack - 1⟩)
              (exec (.store a v) c) (List.mem_singleton.mpr rfl)
              (by dsimp only [exec]; omega) rfl hT
              ⟨by dsimp only [exec]; omega, by dsimp only [exec]; omega, hHp, hW,
               fun h => ⟨(hD h).1, by have := (hD h).2; dsimp only [exec]; omega⟩,
               hkp,
               fun z hz => by dsimp only [exec]; rw [Function.update_of_ne (by omega)]; exact hlo z hz,
               fun k hk => by have hk16 : k.val < 16 := k.isLt; dsimp only [exec]; rw [Function.update_of_ne (by omega)]; exact hfw k hk,
               fun i => dcValSat_step_time (c := c) (c' := exec (.store a v) c) (st := st) (fun _ => rfl) rfl hsSl' htSl' (hRs i),
               fun k => by have hk16 : k.val < 16 := k.isLt; dsimp only [exec]; rw [Function.update_of_ne (by omega)]
                           exact dcValSat_step_time (c := c) (c' := exec (.store a v) c) (st := st) (fun _ => rfl) rfl hsSl' htSl' (hSs k)⟩
              (fun B1 hB1 => touchedBelow_insert rfl (by
                have hP := (hD hoff.1).2
                have hdiv : c.data.regs xP / w ≤ (P0 + S.rateP * (c.time - t0) + S.maxPSlack) / w :=
                  Nat.div_le_div_right (by omega)
                have := hDB hoff.1 c ht0; have := hB_mono c (exec (.store a v) c) (Nat.le_succ _); omega)) hrun
          · cases hst
        · rename_i off; split at hst
          · rename_i hoff; simp only [Bool.and_eq_true, decide_eq_true_eq] at hoff
            injection hst with hnxts; subst hnxts
            dsimp only [dcValSat] at ha_sat
            have hge16 : hp + 16 ≤ c.data.regs a := by omega
            exact finishEdge (c.pc - o + 1, ⟨st.regs, st.scr, st.pSlack - S.rateP, st.sSlack - S.rateS, st.tSlack - 1⟩)
              (exec (.store a v) c) (List.mem_singleton.mpr rfl)
              (by dsimp only [exec]; omega) rfl hT
              ⟨by dsimp only [exec]; omega, by dsimp only [exec]; omega, hHp, hW,
               fun h => ⟨(hD h).1, by have := (hD h).2; dsimp only [exec]; omega⟩,
               hkp,
               fun z hz => by dsimp only [exec]; rw [Function.update_of_ne (by omega)]; exact hlo z hz,
               fun k hk => by have hk16 : k.val < 16 := k.isLt; dsimp only [exec]; rw [Function.update_of_ne (by omega)]; exact hfw k hk,
               fun i => dcValSat_step_time (c := c) (c' := exec (.store a v) c) (st := st) (fun _ => rfl) rfl hsSl' htSl' (hRs i),
               fun k => by have hk16 : k.val < 16 := k.isLt; dsimp only [exec]; rw [Function.update_of_ne (by omega)]
                           exact dcValSat_step_time (c := c) (c' := exec (.store a v) c) (st := st) (fun _ => rfl) rfl hsSl' htSl' (hSs k)⟩
              (fun B1 hB1 => touchedBelow_insert rfl (by
                have := hTB hoff.1 c ht0; have := hB_mono c (exec (.store a v) c) (Nat.le_succ _); omega)) hrun
          · cases hst
      | jump tgt =>
        rw [hi0] at hi hst; dsimp only [dcStep] at hst; split at hst
        · injection hst with hnxts; subst hnxts
          obtain ⟨hT, _, hrun⟩ := runIn_jump_inv hR (by simpa [shiftInstr] using hi) hc'
          exact finishEdge (tgt, ⟨st.regs, st.scr, st.pSlack - S.rateP, st.sSlack - S.rateS, st.tSlack - 1⟩)
            (goto c (o + tgt)) (List.mem_singleton.mpr rfl) rfl rfl hT
            ⟨by dsimp only [goto]; omega, by dsimp only [goto]; omega, hHp, hW,
             fun h => ⟨(hD h).1, by have := (hD h).2; dsimp only [goto]; omega⟩,
             hkp, hlo, hfw,
             fun i => dcValSat_step_time (c := c) (c' := goto c (o + tgt)) (st := st) (fun _ => rfl) rfl hsSl' htSl' (hRs i),
             fun k => dcValSat_step_time (c := c) (c' := goto c (o + tgt)) (st := st) (fun _ => rfl) rfl hsSl' htSl' (hSs k)⟩
            (fun _ _ => touchedBelow_eq rfl) hrun
        · cases hst
      | branch cnd tgt =>
        rw [hi0] at hi hst; dsimp only [dcStep] at hst; split at hst
        · injection hst with hnxts; subst hnxts
          obtain ⟨hT, _, hrun⟩ := runIn_branch_inv hR (by simpa [shiftInstr] using hi) hc'
          let st1 : DCSt := ⟨st.regs, st.scr, st.pSlack - S.rateP, st.sSlack - S.rateS, st.tSlack - 1⟩
          have hsatG : ∀ pc1, DCStSat S w hp dVal P0 aMax S0 t0 c0 (goto c pc1) st1 := fun pc1 =>
            ⟨by dsimp only [goto]; omega, by dsimp only [goto]; omega, hHp, hW,
             fun h => ⟨(hD h).1, by have := (hD h).2; dsimp only [goto, st1]; omega⟩,
             hkp, hlo, hfw,
             fun i => dcValSat_step_time (c := c) (c' := goto c pc1) (st := st) (st' := st1) (fun _ => rfl) rfl hsSl' htSl' (hRs i),
             fun k => dcValSat_step_time (c := c) (c' := goto c pc1) (st := st) (st' := st1) (fun _ => rfl) rfl hsSl' htSl' (hSs k)⟩
          cases hbc : condHolds c cnd
          · rw [hbc] at hrun; simp only [Bool.false_eq_true, ↓reduceIte] at hrun
            exact finishEdge (c.pc - o + 1, st1) (goto c (c.pc + 1)) List.mem_cons_self
              (by dsimp only [goto]; omega) rfl hT (hsatG _) (fun _ _ => touchedBelow_eq rfl) hrun
          · rw [hbc] at hrun; simp only [↓reduceIte] at hrun
            exact finishEdge (tgt, st1) (goto c (o + tgt)) (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
              rfl rfl hT (hsatG _) (fun _ _ => touchedBelow_eq rfl) hrun
        · cases hst
      | _ => rw [hi0] at hst; cases hst
    · rw [runIn_eq_ite, ite_eq_right hR] at hc'
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
      subst hc'
      have heq : c'.pc = o + code0.length := by simp only [InR] at hR; omega
      exact ⟨heq, hex heq, le_rfl, touchedBelow_eq rfl⟩

/-! ## §4. Compositional `shiftCode` rewrite helpers -/

@[expose] def isNoJump (cs : List (RAMInstr numRegs)) : Bool :=
  cs.all fun
    | .jump _ | .branch _ _ => false
    | _ => true

theorem shiftCode_nil (o : Nat) : shiftCode o ([] : List (RAMInstr numRegs)) = [] := rfl

theorem shiftCode_cons (o : Nat) (i : RAMInstr numRegs) (cs : List (RAMInstr numRegs)) :
    shiftCode o (i :: cs) = shiftInstr o i :: shiftCode o cs := rfl

theorem shiftCode_append (o : Nat) (a b : List (RAMInstr numRegs)) :
    shiftCode o (a ++ b) = shiftCode o a ++ shiftCode o b := List.map_append ..

theorem shiftCode_of_isNoJump (o : Nat) {cs : List (RAMInstr numRegs)} (h : isNoJump cs = true) :
    shiftCode o cs = cs := by
  induction cs with
  | nil => rfl
  | cons i rest ih =>
    simp only [isNoJump, List.all_cons, Bool.and_eq_true] at h
    have hi : shiftInstr o i = i := by cases i <;> simp_all [shiftInstr]
    rw [shiftCode_cons, hi, ih h.2]

end Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroDualCfg
