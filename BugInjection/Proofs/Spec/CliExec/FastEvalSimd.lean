/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.FastEvalScalar

/-!
# Closure-Free Floating-Point and SIMD Lane/Shift/Insert Evaluators

Lane helpers (`fastRangeLoop`, `fastMapSimdLanes`, `fastZipSimdLanes`) and `FastState` evaluators
for `fmovGprVec`, `fpCompare`, `simdImmShift`, and `simdInsDup`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.FastEval

open Arm64
open Symbolic.BugInjection.Proofs.CliExec.FastState
open Symbolic.BugInjection.Proofs.CliExec.FastEvalScalar

def fastRangeLoop {β : Type} (start stop : Nat) (init : β) (step : Nat → β → β) : β :=
  (List.range' start (stop - start) 1).foldl (fun acc i => step i acc) init

theorem forIn_list_yield {α β : Type} (step : α → β → β) :
    ∀ (xs : List α) (init : β),
      (forIn (m := Id) xs init (fun i acc => pure (ForInStep.yield (step i acc)))).run =
        xs.foldl (fun acc i => step i acc) init
  | [], init => by simp only [List.forIn_nil, pure, Id.run, List.foldl_nil]
  | x :: xs, init => by
    simp only [List.forIn_cons, bind, pure, List.foldl_cons]
    exact forIn_list_yield step xs (step x init)

theorem fastRangeLoop_eq_forIn {β : Type} (start stop : Nat) (init : β)
    (step : Nat → β → β) :
    fastRangeLoop start stop init step =
      (forIn (m := Id) ([start:stop] : Std.Legacy.Range) init
        (fun i acc => pure (ForInStep.yield (step i acc)))).run := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one]
  exact (forIn_list_yield step (List.range' start (stop - start) 1) init).symm

theorem pure_yield_ite {β : Type} (c : Bool) (t e : β) :
    (pure (ForInStep.yield (if c then t else e)) : Id (ForInStep β)) =
      if c then pure (ForInStep.yield t) else pure (ForInStep.yield e) := by
  cases c <;> rfl

def fastMapSimdLanes (q : Bool) (esize : Nat) (v : BitVec 128)
    (f : BitVec 128 → BitVec 128) : BitVec 128 :=
  let totalBits := if q then 128 else 64
  let numLanes := totalBits / esize
  let mask : BitVec 128 := (1#128 <<< esize) - 1#128
  fastRangeLoop 0 numLanes 0#128 fun i acc =>
    let lane := (v >>> (i * esize)) &&& mask
    let outLane := (f lane) &&& mask
    acc ||| (outLane <<< (i * esize))

theorem fastMapSimdLanes_eq (q : Bool) (esize : Nat) (v : BitVec 128)
    (f : BitVec 128 → BitVec 128) :
    fastMapSimdLanes q esize v f = mapSimdLanes q esize v f := by
  unfold fastMapSimdLanes mapSimdLanes
  exact fastRangeLoop_eq_forIn 0 _ 0#128 _

def fastZipSimdLanes (q : Bool) (esize : Nat) (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) : BitVec 128 :=
  let totalBits := if q then 128 else 64
  let numLanes := totalBits / esize
  let mask : BitVec 128 := (1#128 <<< esize) - 1#128
  fastRangeLoop 0 numLanes 0#128 fun i acc =>
    let a := (vn >>> (i * esize)) &&& mask
    let b := (vm >>> (i * esize)) &&& mask
    let outLane := (f a b) &&& mask
    acc ||| (outLane <<< (i * esize))

theorem fastZipSimdLanes_eq (q : Bool) (esize : Nat) (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) :
    fastZipSimdLanes q esize vn vm f = zipSimdLanes q esize vn vm f := by
  unfold fastZipSimdLanes zipSimdLanes
  exact fastRangeLoop_eq_forIn 0 _ 0#128 _

def fastApplySimdResult (fs : FastState) (rd : BitVec 5) (r : Except String (BitVec 128)) :
    Option FastState :=
  match r with
  | .ok res => some (fs.writeVReg128 rd res).advancePC
  | .error _ => none

theorem fastApplySimdResult_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (rd : BitVec 5) (r : Except String (BitVec 128))
    (heval : fastApplySimdResult fs rd r = some fs') :
    fs'.Agrees (applySimdResult s rd r) := by
  cases r with
  | error _ => nomatch heval
  | ok res =>
    injection heval with heval; subst heval
    exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd res)

def fastApplySimdSatResult (fs : FastState) (rd : BitVec 5) (r : Except String (BitVec 128))
    (satFlags : Option (BitVec 32)) : Option FastState :=
  match r, satFlags with
  | .ok res, none => some (fs.writeVReg128 rd res).advancePC
  | .ok res, some flags => some ((fs.writeVReg128 rd res).orFpsr flags).advancePC
  | .error _, _ => none

theorem fastApplySimdSatResult_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (rd : BitVec 5) (r : Except String (BitVec 128)) (satFlags : Option (BitVec 32))
    (heval : fastApplySimdSatResult fs rd r satFlags = some fs') :
    fs'.Agrees (applySimdSatResult s rd r satFlags) := by
  cases r with
  | error _ => nomatch heval
  | ok res =>
    cases satFlags with
    | none =>
      injection heval with heval; subst heval
      exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd res)
    | some flags =>
      injection heval with heval; subst heval
      exact FastState.advancePC_agrees
        (FastState.orFpsr_agrees (FastState.writeVReg128_agrees h rd res) flags)

def fastExecFmovGprVec (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3)
    (rn rd : BitVec 5) (fs : FastState) : Option FastState :=
  if opcode == 0b110#3 then
    let dstReg := Reg.fromZRBits rd
    if !sf && ftype == 0b00#2 && rmode == 0b00#2 then
      some (fs.writeReg32 dstReg (fs.readVReg32 rn)).advancePC
    else if sf && ftype == 0b01#2 && rmode == 0b00#2 then
      some (fs.writeReg64 dstReg (fs.readVReg64 rn)).advancePC
    else if sf && ftype == 0b10#2 && rmode == 0b01#2 then
      let hi64 := (fs.readVReg128 rn).extractLsb' 64 64
      some (fs.writeReg64 dstReg hi64).advancePC
    else
      none
  else if opcode == 0b111#3 then
    let srcReg := Reg.fromZRBits rn
    if !sf && ftype == 0b00#2 && rmode == 0b00#2 then
      some (fs.writeVReg32 rd (fs.readReg32 srcReg)).advancePC
    else if sf && ftype == 0b01#2 && rmode == 0b00#2 then
      some (fs.writeVReg64 rd (fs.readReg64 srcReg)).advancePC
    else if sf && ftype == 0b10#2 && rmode == 0b01#2 then
      let lo64 := (fs.readVReg128 rd).truncate 64
      let hi64 := fs.readReg64 srcReg
      some (fs.writeVReg128 rd (hi64 ++ lo64)).advancePC
    else
      none
  else if opcode == 0b000#3 || opcode == 0b001#3 then
    let unsigned := opcode == 0b001#3
    let dstReg := Reg.fromZRBits rd
    if !sf && ftype == 0b00#2 then
      let x := fs.readVReg32 rn
      some ((fs.writeReg32 dstReg (evalFpToInt32_32 unsigned rmode x)).orFpsr
        (evalFpToIntFlags32_32 unsigned rmode x)).advancePC
    else if sf && ftype == 0b00#2 then
      let x := fs.readVReg32 rn
      some ((fs.writeReg64 dstReg (evalFpToInt64_32 unsigned rmode x)).orFpsr
        (evalFpToIntFlags64_32 unsigned rmode x)).advancePC
    else if !sf && ftype == 0b01#2 then
      let x := fs.readVReg64 rn
      some ((fs.writeReg32 dstReg (evalFpToInt32_64 unsigned rmode x)).orFpsr
        (evalFpToIntFlags32_64 unsigned rmode x)).advancePC
    else if sf && ftype == 0b01#2 then
      let x := fs.readVReg64 rn
      some ((fs.writeReg64 dstReg (evalFpToInt64_64 unsigned rmode x)).orFpsr
        (evalFpToIntFlags64_64 unsigned rmode x)).advancePC
    else
      none
  else if rmode == 0b00#2 && (opcode == 0b100#3 || opcode == 0b101#3) then
    let unsigned := opcode == 0b101#3
    let dstReg := Reg.fromZRBits rd
    if !sf && ftype == 0b00#2 then
      let x := fs.readVReg32 rn
      some ((fs.writeReg32 dstReg (evalFpToIntRound32_32 unsigned .RNA 0 x)).orFpsr
        (evalFpToIntRoundFlags32_32 unsigned .RNA 0 x)).advancePC
    else if sf && ftype == 0b00#2 then
      let x := fs.readVReg32 rn
      some ((fs.writeReg64 dstReg (evalFpToIntRound64_32 unsigned .RNA 0 x)).orFpsr
        (evalFpToIntRoundFlags64_32 unsigned .RNA 0 x)).advancePC
    else if !sf && ftype == 0b01#2 then
      let x := fs.readVReg64 rn
      some ((fs.writeReg32 dstReg (evalFpToIntRound32_64 unsigned .RNA 0 x)).orFpsr
        (evalFpToIntRoundFlags32_64 unsigned .RNA 0 x)).advancePC
    else if sf && ftype == 0b01#2 then
      let x := fs.readVReg64 rn
      some ((fs.writeReg64 dstReg (evalFpToIntRound64_64 unsigned .RNA 0 x)).orFpsr
        (evalFpToIntRoundFlags64_64 unsigned .RNA 0 x)).advancePC
    else
      none
  else if rmode == 0b00#2 && (opcode == 0b010#3 || opcode == 0b011#3) then
    let unsigned := opcode == 0b011#3
    let srcReg := Reg.fromZRBits rn
    if !sf && ftype == 0b00#2 then
      let x := fs.readReg32 srcReg
      some ((fs.writeVReg32 rd (evalIntToFp32_32 unsigned x)).orFpsr
        (evalIntToFpFlags32_32 unsigned x)).advancePC
    else if sf && ftype == 0b00#2 then
      let x := fs.readReg64 srcReg
      some ((fs.writeVReg32 rd (evalIntToFp32_64 unsigned x)).orFpsr
        (evalIntToFpFlags32_64 unsigned x)).advancePC
    else if !sf && ftype == 0b01#2 then
      let x := fs.readReg32 srcReg
      some ((fs.writeVReg64 rd (evalIntToFp64_32 unsigned x)).orFpsr
        (evalIntToFpFlags64_32 unsigned x)).advancePC
    else if sf && ftype == 0b01#2 then
      let x := fs.readReg64 srcReg
      some ((fs.writeVReg64 rd (evalIntToFp64_64 unsigned x)).orFpsr
        (evalIntToFpFlags64_64 unsigned x)).advancePC
    else
      none
  else
    none

private theorem fmov_leaf_reg32_fpsr {fs : FastState} {s : State} (h : fs.Agrees s)
    (r : Reg) (v : BitVec 32) (f : BitVec 32) :
    (((fs.writeReg32 r v).orFpsr f).advancePC).Agrees
      (((s.writeReg32 r v).orFpsr f).advancePC) :=
  FastState.advancePC_agrees (FastState.orFpsr_agrees (FastState.writeReg32_agrees h r v) f)

private theorem fmov_leaf_reg64_fpsr {fs : FastState} {s : State} (h : fs.Agrees s)
    (r : Reg) (v : BitVec 64) (f : BitVec 32) :
    (((fs.writeReg64 r v).orFpsr f).advancePC).Agrees
      (((s.writeReg64 r v).orFpsr f).advancePC) :=
  FastState.advancePC_agrees (FastState.orFpsr_agrees (FastState.writeReg64_agrees h r v) f)

private theorem fmov_leaf_vreg32_fpsr {fs : FastState} {s : State} (h : fs.Agrees s)
    (rd : BitVec 5) (v : BitVec 32) (f : BitVec 32) :
    (((fs.writeVReg32 rd v).orFpsr f).advancePC).Agrees
      (((s.writeVReg32 rd v).orFpsr f).advancePC) :=
  FastState.advancePC_agrees (FastState.orFpsr_agrees (writeVReg32_agrees h rd v) f)

private theorem fmov_leaf_vreg64_fpsr {fs : FastState} {s : State} (h : fs.Agrees s)
    (rd : BitVec 5) (v : BitVec 64) (f : BitVec 32) :
    (((fs.writeVReg64 rd v).orFpsr f).advancePC).Agrees
      (((s.writeVReg64 rd v).orFpsr f).advancePC) :=
  FastState.advancePC_agrees (FastState.orFpsr_agrees (writeVReg64_agrees h rd v) f)

theorem fastExecFmovGprVec_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {sf : Bool} {ftype rmode : BitVec 2} {opcode : BitVec 3}
    {rn rd : BitVec 5}
    (heval : fastExecFmovGprVec sf ftype rmode opcode rn rd fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.fmovGprVec sf ftype rmode opcode rn rd) s) := by
  unfold fastExecFmovGprVec at heval
  simp only [readVReg32_eq h, readVReg64_eq h, FastState.readVReg128_eq h,
      FastState.readReg32_eq h, FastState.readReg64_eq h] at heval
  simp only [execInstWithSvc]
  by_cases h1 : (opcode == 0b110#3) = true
  · simp only [h1, ↓reduceIte] at heval ⊢
    by_cases ha : ((!sf && ftype == 0b00#2) && rmode == 0b00#2) = true
    · simp only [ha, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
      exact FastState.advancePC_agrees (FastState.writeReg32_agrees h _ _)
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      by_cases hb : ((sf && ftype == 0b01#2) && rmode == 0b00#2) = true
      · simp only [hb, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
        exact FastState.advancePC_agrees (FastState.writeReg64_agrees h _ _)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at heval ⊢
        by_cases hc : ((sf && ftype == 0b10#2) && rmode == 0b01#2) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
          exact FastState.advancePC_agrees (FastState.writeReg64_agrees h _ _)
        · simp [hc] at heval
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases h2 : (opcode == 0b111#3) = true
    · simp only [h2, ↓reduceIte] at heval ⊢
      by_cases ha : ((!sf && ftype == 0b00#2) && rmode == 0b00#2) = true
      · simp only [ha, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
        exact FastState.advancePC_agrees (writeVReg32_agrees h _ _)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at heval ⊢
        by_cases hb : ((sf && ftype == 0b01#2) && rmode == 0b00#2) = true
        · simp only [hb, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
          exact FastState.advancePC_agrees (writeVReg64_agrees h _ _)
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          by_cases hc : ((sf && ftype == 0b10#2) && rmode == 0b01#2) = true
          · simp only [hc, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
            exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h _ _)
          · simp [hc] at heval
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      by_cases h3 : (opcode == 0b000#3 || opcode == 0b001#3) = true
      · simp only [h3, ↓reduceIte] at heval ⊢
        by_cases ha : (!sf && ftype == 0b00#2) = true
        · simp only [ha, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
          exact fmov_leaf_reg32_fpsr h _ _ _
        · simp only [ha, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          by_cases hb : (sf && ftype == 0b00#2) = true
          · simp only [hb, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
            exact fmov_leaf_reg64_fpsr h _ _ _
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at heval ⊢
            by_cases hc : (!sf && ftype == 0b01#2) = true
            · simp only [hc, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
              exact fmov_leaf_reg32_fpsr h _ _ _
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at heval ⊢
              by_cases hd : (sf && ftype == 0b01#2) = true
              · simp only [hd, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
                exact fmov_leaf_reg64_fpsr h _ _ _
              · simp [hd] at heval
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at heval ⊢
        by_cases h4 : (rmode == 0b00#2 && (opcode == 0b100#3 || opcode == 0b101#3)) = true
        · simp only [h4, ↓reduceIte] at heval ⊢
          by_cases ha : (!sf && ftype == 0b00#2) = true
          · simp only [ha, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
            exact fmov_leaf_reg32_fpsr h _ _ _
          · simp only [ha, Bool.false_eq_true, ↓reduceIte] at heval ⊢
            by_cases hb : (sf && ftype == 0b00#2) = true
            · simp only [hb, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
              exact fmov_leaf_reg64_fpsr h _ _ _
            · simp only [hb, Bool.false_eq_true, ↓reduceIte] at heval ⊢
              by_cases hc : (!sf && ftype == 0b01#2) = true
              · simp only [hc, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
                exact fmov_leaf_reg32_fpsr h _ _ _
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at heval ⊢
                by_cases hd : (sf && ftype == 0b01#2) = true
                · simp only [hd, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
                  exact fmov_leaf_reg64_fpsr h _ _ _
                · simp [hd] at heval
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          by_cases h5 : (rmode == 0b00#2 && (opcode == 0b010#3 || opcode == 0b011#3)) = true
          · simp only [h5, ↓reduceIte] at heval ⊢
            by_cases ha : (!sf && ftype == 0b00#2) = true
            · simp only [ha, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
              exact fmov_leaf_vreg32_fpsr h _ _ _
            · simp only [ha, Bool.false_eq_true, ↓reduceIte] at heval ⊢
              by_cases hb : (sf && ftype == 0b00#2) = true
              · simp only [hb, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
                exact fmov_leaf_vreg32_fpsr h _ _ _
              · simp only [hb, Bool.false_eq_true, ↓reduceIte] at heval ⊢
                by_cases hc : (!sf && ftype == 0b01#2) = true
                · simp only [hc, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
                  exact fmov_leaf_vreg64_fpsr h _ _ _
                · simp only [hc, Bool.false_eq_true, ↓reduceIte] at heval ⊢
                  by_cases hd : (sf && ftype == 0b01#2) = true
                  · simp only [hd, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
                    exact fmov_leaf_vreg64_fpsr h _ _ _
                  · simp [hd] at heval
          · simp [h5] at heval

def fastExecFpCompare (ftype : BitVec 2) (rm : BitVec 5) (op : BitVec 2)
    (rn opcode2 : BitVec 5) (fs : FastState) : Option FastState :=
  if op == 0b00#2 &&
      (opcode2 == 0b00000#5 || opcode2 == 0b01000#5 ||
       opcode2 == 0b10000#5 || opcode2 == 0b11000#5) then
    let withZero := opcode2.getLsbD 3
    let signalNaN := opcode2.getLsbD 4
    if ftype == 0b00#2 then
      let lhs := fs.readVReg32 rn
      let rhs := if withZero then 0#32 else fs.readVReg32 rm
      some ((fs.setPState (evalFpCmp32 signalNaN lhs rhs)).orFpsr
        (evalFpCmpFlags32 signalNaN lhs rhs)).advancePC
    else if ftype == 0b01#2 then
      let lhs := fs.readVReg64 rn
      let rhs := if withZero then 0#64 else fs.readVReg64 rm
      some ((fs.setPState (evalFpCmp64 signalNaN lhs rhs)).orFpsr
        (evalFpCmpFlags64 signalNaN lhs rhs)).advancePC
    else
      none
  else
    none

theorem fastExecFpCompare_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {ftype : BitVec 2} {rm : BitVec 5} {op : BitVec 2}
    {rn opcode2 : BitVec 5}
    (heval : fastExecFpCompare ftype rm op rn opcode2 fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.fpCompare ftype rm op rn opcode2) s) := by
  unfold fastExecFpCompare at heval
  rw [readVReg32_eq h rn, readVReg32_eq h rm, readVReg64_eq h rn, readVReg64_eq h rm] at heval
  simp only [execInstWithSvc]
  by_cases h1 : (op == 0b00#2 &&
      (opcode2 == 0b00000#5 || opcode2 == 0b01000#5 ||
       opcode2 == 0b10000#5 || opcode2 == 0b11000#5)) = true
  · simp only [h1, ↓reduceIte] at heval ⊢
    by_cases ha : (ftype == 0b00#2) = true
    · simp only [ha, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
      exact FastState.advancePC_agrees (FastState.orFpsr_agrees (FastState.setPState_agrees h _) _)
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      by_cases hb : (ftype == 0b01#2) = true
      · simp only [hb, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
        exact FastState.advancePC_agrees
          (FastState.orFpsr_agrees (FastState.setPState_agrees h _) _)
      · simp [hb] at heval
  · simp [h1] at heval

def fastEvalSimdImmShiftNonZeroExt (q op : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (opc : BitVec 5) (vd vn : BitVec 128) : Except String (BitVec 128) :=
  let immhb := (immh ++ immb).toNat
  let esize := if immhb >= 64 then 64 else if immhb >= 32 then 32 else if immhb >= 16 then 16 else 8
  let shiftLeftAmt := immhb - esize
  let shiftRightAmt := 2 * esize - immhb
  if (opc == 0b00000#5 || opc == 0b00010#5 || opc == 0b00100#5 || opc == 0b00110#5) &&
      !(immh.getLsbD 3 && !q) then
    let round := opc == 0b00100#5 || opc == 0b00110#5
    let accum := opc == 0b00010#5 || opc == 0b00110#5
    let res := fastZipSimdLanes q esize vn vd (fun lane acc =>
      let val := if op then simdLaneUInt esize lane else simdLaneSInt esize lane
      let sh := intToSimdLane esize (aslRShr val shiftRightAmt round)
      if accum then acc + sh else sh)
    .ok res
  else if op && opc == 0b01100#5 && !(immh.getLsbD 3 && !q) then
    let res := fastMapSimdLanes q esize vn (fun lane =>
      aslUnsignedSat esize ((simdLaneSInt esize lane) * Int.ofNat (1 <<< shiftLeftAmt)))
    .ok res
  else if opc == 0b01110#5 && !(immh.getLsbD 3 && !q) then
    let res := fastMapSimdLanes q esize vn (fun lane =>
      let val := if op then simdLaneUInt esize lane else simdLaneSInt esize lane
      aslSat esize (val * Int.ofNat (1 <<< shiftLeftAmt)) op)
    .ok res
  else if (opc == 0b10000#5 || opc == 0b10001#5) && !immh.getLsbD 3 then
    let round := opc.getLsbD 0
    let res := narrowSimdLanes q esize vd vn (fun wide =>
      if !op then
        intToSimdLane esize (aslRShr (simdLaneUInt (2 * esize) wide) shiftRightAmt round)
      else
        aslUnsignedSat esize (aslRShr (simdLaneSInt (2 * esize) wide) shiftRightAmt round))
    .ok res
  else if (opc == 0b10010#5 || opc == 0b10011#5) && !immh.getLsbD 3 then
    let round := opc.getLsbD 0
    let res := narrowSimdLanes q esize vd vn (fun wide =>
      let val := if op then simdLaneUInt (2 * esize) wide else simdLaneSInt (2 * esize) wide
      aslSat esize (aslRShr val shiftRightAmt round) op)
    .ok res
  else if !op && opc == 0b10100#5 && !immh.getLsbD 3 then
    let half : BitVec 128 := if q then vn >>> 64 else (vn.truncate 64).zeroExtend 128
    let dstEsize := 2 * esize
    let numLanes := 64 / esize
    let res : BitVec 128 :=
      (List.range numLanes).foldl (fun acc e =>
        let lane := getSimdLane half esize e
        let sVal := (simdLaneSInt esize lane) * Int.ofNat (1 <<< shiftLeftAmt)
        let wide := intToSimdLane dstEsize sVal
        acc ||| (wide <<< (e * dstEsize))) 0#128
    .ok res
  else if (opc == 0b11100#5 || opc == 0b11111#5) && (immh.extractLsb' 2 2 != 0#2) &&
      !(immh.getLsbD 3 && !q) then
    let mnem :=
      if opc == 0b11100#5 then (if op then "UCVTF" else "SCVTF")
      else (if op then "FCVTZU" else "FCVTZS")
    .error s!"unsupported AdvSIMD: simdImmShift vector-FP fixed-point {mnem} (q={if q then 1 else 0} u={if op then 1 else 0} immh={immh.toNat} immb={immb.toNat} opcode={opc.toNat}) — vector FP not modeled in Arm64/Trusted/ISA"
  else
    .error s!"unsupported AdvSIMD: simdImmShift (q={if q then 1 else 0} u={if op then 1 else 0} immh={immh.toNat} immb={immb.toNat} opcode={opc.toNat}) — architecturally UNDEFINED"

theorem fastEvalSimdImmShiftNonZeroExt_eq (q op : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (opc : BitVec 5) (vd vn : BitVec 128) :
    fastEvalSimdImmShiftNonZeroExt q op immh immb opc vd vn =
      evalSimdImmShiftNonZeroExt q op immh immb opc vd vn := by
  unfold fastEvalSimdImmShiftNonZeroExt evalSimdImmShiftNonZeroExt
  simp only [fastZipSimdLanes_eq, fastMapSimdLanes_eq]

def fastExecSimdImmShift (q op : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (opc rn rd : BitVec 5) (fs : FastState) : Option FastState :=
  if immh == 0#4 then
    if opc.getLsbD 0 then
      fastApplySimdResult fs rd (evalSimdModImmExt q op immb opc rn (fs.readVReg128 rd))
    else
      let imm8 : BitVec 8 := immb ++ rn
      let cmode := opc.extractLsb' 1 4
      let writeD64 (d64 : BitVec 64) : Option FastState :=
        let res128 : BitVec 128 := if q then d64 ++ d64 else d64.zeroExtend 128
        some (fs.writeVReg128 rd res128).advancePC
      if !op && cmode == 0b1110#4 then
        writeD64 (imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8)
      else if op && cmode == 0b1110#4 then
        let b (i : Nat) : BitVec 8 := if imm8.getLsbD i then 0xff#8 else 0x00#8
        writeD64 (b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0)
      else if !op && (cmode &&& 0b1001#4) == 0b0000#4 then
        let sh := (cmode.extractLsb' 1 2).toNat * 8
        let w32 : BitVec 32 := (imm8.zeroExtend 32) <<< sh
        writeD64 (w32 ++ w32)
      else if !op && (cmode &&& 0b1101#4) == 0b1000#4 then
        let sh := (cmode.extractLsb' 1 1).toNat * 8
        let h16 : BitVec 16 := (imm8.zeroExtend 16) <<< sh
        writeD64 (h16 ++ h16 ++ h16 ++ h16)
      else
        fastApplySimdResult fs rd (evalSimdModImmExt q op immb opc rn (fs.readVReg128 rd))
  else
    let immhb := (immh ++ immb).toNat
    let esize :=
      if immhb >= 64 then 64 else if immhb >= 32 then 32 else if immhb >= 16 then 16 else 8
    let shiftLeftAmt := immhb - esize
    let shiftRightAmt := 2 * esize - immhb
    let vn := fs.readVReg128 rn
    if !op && opc == 0b01010#5 && !(immh.getLsbD 3 && !q) then
      let res := fastMapSimdLanes q esize vn (fun lane => lane <<< shiftLeftAmt)
      some (fs.writeVReg128 rd res).advancePC
    else if op && opc == 0b10100#5 && !immh.getLsbD 3 then
      let half : BitVec 64 := if q then vn.extractLsb' 64 64 else vn.truncate 64
      let dstEsize := 2 * esize
      let numLanes := 64 / esize
      let srcMask : BitVec 64 := (1#64 <<< esize) - 1#64
      let res : BitVec 128 :=
        fastRangeLoop 0 numLanes 0#128 fun i acc =>
          let lane64 := (half >>> (i * esize)) &&& srcMask
          let wide128 := (lane64.zeroExtend 128) <<< shiftLeftAmt
          acc ||| (wide128 <<< (i * dstEsize))
      some (fs.writeVReg128 rd res).advancePC
    else if op && opc == 0b00000#5 && !(immh.getLsbD 3 && !q) then
      let res := fastMapSimdLanes q esize vn (fun lane => lane >>> shiftRightAmt)
      some (fs.writeVReg128 rd res).advancePC
    else if op && (opc == 0b01000#5 || opc == 0b01010#5) && !(immh.getLsbD 3 && !q) then
      let isSli := opc == 0b01010#5
      let laneMask : BitVec 128 := (1#128 <<< esize) - 1#128
      let res := fastZipSimdLanes q esize vn (fs.readVReg128 rd) (fun a d =>
        let m : BitVec 128 :=
          if isSli then (laneMask <<< shiftLeftAmt) &&& laneMask else laneMask >>> shiftRightAmt
        let sh := if isSli then (a <<< shiftLeftAmt) &&& laneMask else a >>> shiftRightAmt
        (d &&& ~~~m) ||| (sh &&& m))
      some (fs.writeVReg128 rd res).advancePC
    else
      fastApplySimdSatResult fs rd
        (fastEvalSimdImmShiftNonZeroExt q op immh immb opc (fs.readVReg128 rd) vn)
        (evalSimdImmShiftNonZeroExtSatFlags q op immh immb opc vn)

theorem fastExecSimdImmShift_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {q op : Bool} {immh : BitVec 4} {immb : BitVec 3}
    {opc rn rd : BitVec 5}
    (heval : fastExecSimdImmShift q op immh immb opc rn rd fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.simdImmShift q op immh immb opc rn rd) s) := by
  unfold fastExecSimdImmShift at heval
  simp only [fastMapSimdLanes_eq, fastZipSimdLanes_eq, fastRangeLoop_eq_forIn,
    fastEvalSimdImmShiftNonZeroExt_eq] at heval
  rw [FastState.readVReg128_eq h rd, FastState.readVReg128_eq h rn] at heval
  simp only [execInstWithSvc]
  by_cases h0 : (immh == 0#4) = true
  · simp only [h0, ↓reduceIte] at heval ⊢
    by_cases hopc0 : opc.getLsbD 0 = true
    · simp only [hopc0, ↓reduceIte] at heval ⊢
      exact fastApplySimdResult_sound h rd _ heval
    · simp only [hopc0, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      set cmode := opc.extractLsb' 1 4
      by_cases ha : (!op && cmode == 0b1110#4) = true
      · simp only [ha, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
        exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at heval ⊢
        by_cases hb : (op && cmode == 0b1110#4) = true
        · simp only [hb, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
          exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          by_cases hc : (!op && (cmode &&& 0b1001#4) == 0b0000#4) = true
          · simp only [hc, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
            exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at heval ⊢
            by_cases hd : (!op && (cmode &&& 0b1101#4) == 0b1000#4) = true
            · simp only [hd, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
              exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
            · simp only [hd, Bool.false_eq_true, ↓reduceIte] at heval ⊢
              exact fastApplySimdResult_sound h rd _ heval
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases ha : ((!op && opc == 0b01010#5) && !(immh.getLsbD 3 && !q)) = true
    · simp only [ha, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
      exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      by_cases hb : ((op && opc == 0b10100#5) && !immh.getLsbD 3) = true
      · simp only [hb, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
        exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at heval ⊢
        by_cases hc : ((op && opc == 0b00000#5) && !(immh.getLsbD 3 && !q)) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
          exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          by_cases hd : ((op && (opc == 0b01000#5 || opc == 0b01010#5)) &&
              !(immh.getLsbD 3 && !q)) = true
          · simp only [hd, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
            exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
          · simp only [hd, Bool.false_eq_true, ↓reduceIte] at heval ⊢
            exact fastApplySimdSatResult_sound h rd _ _ heval

def fastExecSimdInsDup (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4)
    (rn rd : BitVec 5) (fs : FastState) : Option FastState :=
  if (imm5.extractLsb' 0 4) == 0#4 then
    none
  else
    let esize : Nat :=
      if (imm5.extractLsb' 0 1) == 1#1 then 8
      else if (imm5.extractLsb' 0 2) == 2#2 then 16
      else if (imm5.extractLsb' 0 3) == 4#3 then 32
      else 64
    let dstIdx : Nat :=
      if esize == 8 then imm5.toNat >>> 1
      else if esize == 16 then imm5.toNat >>> 2
      else if esize == 32 then imm5.toNat >>> 3
      else imm5.toNat >>> 4
    let mask : BitVec 128 := (1#128 <<< esize) - 1#128
    if !op && imm4 == 0b0001#4 && !(esize == 64 && !q) then
      let elem := ((fs.readReg64 (Reg.fromZRBits rn)).zeroExtend 128) &&& mask
      let res := fastMapSimdLanes q esize 0#128 (fun _ => elem)
      some (fs.writeVReg128 rd res).advancePC
    else if !op && imm4 == 0b0000#4 && !(esize == 64 && !q) then
      let elem := getSimdLane (fs.readVReg128 rn) esize dstIdx
      let res := fastMapSimdLanes q esize 0#128 (fun _ => elem)
      some (fs.writeVReg128 rd res).advancePC
    else if q && !op && imm4 == 0b0011#4 then
      let elem := ((fs.readReg64 (Reg.fromZRBits rn)).zeroExtend 128) &&& mask
      let old := fs.readVReg128 rd
      let clearMask := ~~~(mask <<< (dstIdx * esize))
      let res := (old &&& clearMask) ||| (elem <<< (dstIdx * esize))
      some (fs.writeVReg128 rd res).advancePC
    else if !op && imm4 == 0b0111#4 && ((q && esize == 64) || (!q && esize < 64)) then
      let elem := (getSimdLane (fs.readVReg128 rn) esize dstIdx).truncate 64
      let w : Width := if q then .W64 else .W32
      some (fs.writeReg w (Reg.fromZRBits rd) elem).advancePC
    else if !op && imm4 == 0b0101#4 && ((q && esize < 64) || (!q && esize < 32)) then
      let elem := (getSimdLane (fs.readVReg128 rn) esize dstIdx).truncate 64
      let signExt :=
        if elem.getLsbD (esize - 1) then elem ||| ~~~((1#64 <<< esize) - 1#64) else elem
      let w : Width := if q then .W64 else .W32
      some (fs.writeReg w (Reg.fromZRBits rd) signExt).advancePC
    else if q && op then
      let srcIdx : Nat :=
        if esize == 8 then imm4.toNat
        else if esize == 16 then imm4.toNat >>> 1
        else if esize == 32 then imm4.toNat >>> 2
        else imm4.toNat >>> 3
      let elem := getSimdLane (fs.readVReg128 rn) esize srcIdx
      let old := fs.readVReg128 rd
      let clearMask := ~~~(mask <<< (dstIdx * esize))
      let res := (old &&& clearMask) ||| (elem <<< (dstIdx * esize))
      some (fs.writeVReg128 rd res).advancePC
    else
      none

theorem fastExecSimdInsDup_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4}
    {rn rd : BitVec 5}
    (heval : fastExecSimdInsDup q op imm5 imm4 rn rd fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.simdInsDup q op imm5 imm4 rn rd) s) := by
  unfold fastExecSimdInsDup at heval
  simp only [fastMapSimdLanes_eq] at heval
  rw [FastState.readReg64_eq h, FastState.readVReg128_eq h rn,
      FastState.readVReg128_eq h rd] at heval
  simp only [execInstWithSvc]
  by_cases h0 : ((imm5.extractLsb' 0 4) == 0#4) = true
  · simp [h0] at heval
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    set esize : Nat :=
      if (imm5.extractLsb' 0 1) == 1#1 then 8
      else if (imm5.extractLsb' 0 2) == 2#2 then 16
      else if (imm5.extractLsb' 0 3) == 4#3 then 32
      else 64
    by_cases ha : ((!op && imm4 == 0b0001#4) && !(esize == 64 && !q)) = true
    · simp only [ha, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
      exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      by_cases hb : ((!op && imm4 == 0b0000#4) && !(esize == 64 && !q)) = true
      · simp only [hb, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
        exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at heval ⊢
        by_cases hc : ((q && !op) && imm4 == 0b0011#4) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
          exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          by_cases hd : ((!op && imm4 == 0b0111#4) &&
              ((q && esize == 64) || (!q && decide (esize < 64)))) = true
          · simp only [hd, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
            exact FastState.advancePC_agrees (FastState.writeReg_agrees h _ _ _)
          · simp only [hd, Bool.false_eq_true, ↓reduceIte] at heval ⊢
            by_cases he : ((!op && imm4 == 0b0101#4) &&
                ((q && decide (esize < 64)) || (!q && decide (esize < 32)))) = true
            · simp only [he, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
              exact FastState.advancePC_agrees (FastState.writeReg_agrees h _ _ _)
            · simp only [he, Bool.false_eq_true, ↓reduceIte] at heval ⊢
              by_cases hf : (q && op) = true
              · simp only [hf, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
                exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
              · simp [hf] at heval


end Symbolic.BugInjection.Proofs.CliExec.FastEval
