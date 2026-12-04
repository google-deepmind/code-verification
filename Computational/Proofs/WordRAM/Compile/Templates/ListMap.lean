/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.ListLoops  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Fits  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile  -- proof-setup: allow-public-import

/-!
# Templates.ListMap: the bounded list loops `mapB K l f` and `foldrB K l z f`

Untrusted. Code, `ExprOK`, `GenOK` (`B = 28`), `GenW` and `ExtL 52` lemmas for `mapB K l f`
(`((l.eval ρ).take K).map f`) and `foldrB K l z f` (`((l.eval ρ).take K).foldr f (z.eval ρ)`).
Both share the 6-step/item forward array-fill loop `fillBody` and backwards `ListLoops.dw_det` pass.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.ListMap

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMCond RAMBinOp Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr bits)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt BlockAt.left
  BlockAt.right BlockAt.singleton)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc goto_data condHolds spec_branch)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots FrameRepr Repr
  FrameDiscipline EnvFitsW ValFitsW exprFitsW cellPtr)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val foldr_prop)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe AgreeOn Repr_transfer
  cellPtr_congr cellPtr_succ execs_queries)
open Computational.Proofs.WordRAM.Compile.Compose (Mid seq_det straight_det pre_of_mid
  disc_repr FramePre.mono_head repr_keep)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK loopX foldrX blockAt_cast)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum wideSum_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP wideSum_lit wideSum_branch GenW offs_cons)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (pre_fits fits_one)
open Computational.Proofs.WordRAM.Compile.Templates.ListLoops (dwFn dwTime dwTime_eq dw_det
  blockSpec_pointwise)

/-! ## Scratch registers -/

/-- Scratch register 2. -/
@[expose] def r2 : Fin numRegs := ⟨2, by decide⟩
/-- Scratch register 3. -/
@[expose] def r3 : Fin numRegs := ⟨3, by decide⟩
/-- Scratch register 4. -/
@[expose] def r4 : Fin numRegs := ⟨4, by decide⟩
/-- Scratch register 5. -/
@[expose] def r5 : Fin numRegs := ⟨5, by decide⟩
/-- Scratch register 6. -/
@[expose] def r6 : Fin numRegs := ⟨6, by decide⟩
/-- Scratch register 7. -/
@[expose] def r7 : Fin numRegs := ⟨7, by decide⟩
/-- Scratch register 8. -/
@[expose] def r8 : Fin numRegs := ⟨8, by decide⟩
/-- Scratch register 9. -/
@[expose] def r9 : Fin numRegs := ⟨9, by decide⟩
/-- Scratch register 10. -/
@[expose] def r10 : Fin numRegs := ⟨10, by decide⟩
/-- Scratch register 11. -/
@[expose] def r11 : Fin numRegs := ⟨11, by decide⟩
/-- Scratch register 12. -/
@[expose] def r12 : Fin numRegs := ⟨12, by decide⟩
/-- Scratch register 13. -/
@[expose] def r13 : Fin numRegs := ⟨13, by decide⟩

/-! ## Code blocks -/

section Code

variable {w : Nat}

/-- Forward array-fill body (5 steps, plus 1 back-branch). -/
@[expose] def fillBody : List (RAMInstr numRegs) :=
  [.bin .add r8 r8 r6, .load r8 r8, .load r7 r8, .bin .add regHp regHp r6, .store regHp r7]

/-- Initialize the backwards `dw_det` slots after `fillBody`: slot `dst + 1 := regHp`, `dst + 3 := r7`. -/
@[expose] def initDW : List (RAMInstr numRegs) :=
  [.store r3 regHp, .bin .add r5 r5 r6, .store r5 r7]

/-- Entry of `mapB` (list header in slot `dst`). -/
@[expose] def mapEntry (K dst : Nat) : List (RAMInstr numRegs) :=
  [.const r2 dst, .bin .add r2 regFp r2, .const r6 1, .load r8 r2, .load r5 r8,
   .const r9 K, .bin .sub r12 r9 r5, .bin .sub r12 r9 r12, .const r9 0]

/-- Non-empty setup of `mapB` before `fillBody`. -/
@[expose] def mapFillPre : List (RAMInstr numRegs) :=
  [.store r2 r9, .store regHp r12, .bin .add r3 r2 r6, .bin .add r5 r3 r6,
   .store r5 regHp, .bin .add r12 regHp r12]

/-- Per-item backwards tail of `mapB` (21 steps). -/
@[expose] def mapPost (dst : Nat) : List (RAMInstr numRegs) :=
  [.const r2 dst, .bin .add r2 regFp r2, .const r6 1,
   .bin .add r3 r2 r6, .bin .add r4 r3 r6, .bin .add r5 r4 r6, .bin .add r7 r5 r6,
   .load r7 r7, .load r9 r2, .load r8 r3, .load r10 r4,
   .bin .sub r11 r8 r6, .load r12 r11,
   .store regHp r7, .bin .add r13 regHp r6, .store r13 r9,
   .copy r9 regHp, .store r2 r9, .bin .add regHp r13 r6,
   .store r3 r11, .store r5 r12]

/-- Exit of `mapB` (5 steps): allocates header `[r12, r9]` at `regHp` and stores its pointer in `mem[r2]`. -/
@[expose] def mapExit : List (RAMInstr numRegs) :=
  [.store regHp r12, .bin .add r7 regHp r6, .store r7 r9, .store r2 regHp,
   .bin .add regHp r7 r6]

/-- Entry of `foldrB` (`z` in slot `dst`, list header in slot `dst + 1`). -/
@[expose] def foldrEntry (K dst : Nat) : List (RAMInstr numRegs) :=
  [.const r2 dst, .bin .add r2 regFp r2, .const r6 1, .bin .add r3 r2 r6,
   .load r8 r3, .load r5 r8, .const r9 K, .bin .sub r12 r9 r5, .bin .sub r12 r9 r12]

/-- Non-empty setup of `foldrB` before `fillBody`. -/
@[expose] def foldrFillPre : List (RAMInstr numRegs) :=
  [.bin .add r5 r3 r6, .store r5 regHp, .bin .add r12 regHp r12]

/-- Per-item backwards tail of `foldrB` (15 steps). -/
@[expose] def foldrPost (dst : Nat) : List (RAMInstr numRegs) :=
  [.const r2 dst, .bin .add r2 regFp r2, .const r6 1,
   .bin .add r3 r2 r6, .bin .add r4 r3 r6, .bin .add r5 r4 r6, .bin .add r7 r5 r6,
   .load r7 r7, .load r8 r3, .load r10 r4,
   .bin .sub r11 r8 r6, .load r12 r11,
   .store r2 r7, .store r3 r11, .store r5 r12]

theorem fillBody_length : fillBody.length = 5 := rfl
theorem initDW_length : initDW.length = 3 := rfl
theorem mapEntry_length (K dst : Nat) : (mapEntry K dst).length = 9 := rfl
theorem mapFillPre_length : mapFillPre.length = 6 := rfl
theorem mapPost_length (dst : Nat) : (mapPost dst).length = 21 := rfl
theorem mapExit_length : mapExit.length = 5 := rfl
theorem foldrEntry_length (K dst : Nat) : (foldrEntry K dst).length = 9 := rfl
theorem foldrFillPre_length : foldrFillPre.length = 3 := rfl
theorem foldrPost_length (dst : Nat) : (foldrPost dst).length = 15 := rfl

local macro "lm_exec" id:term : tactic =>
  `(tactic| (
    repeat' apply And.intro
    all_goals first
      | exact execs_queries _ _
      | simp [$id:term, exec, RAMData.set, Function.update, RAMBinOp.eval,
          r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, regFp, regHp, Nat.add_assoc]))

local macro "lm_safe_one" id:term "," h:ident : tactic =>
  `(tactic| (
    simp [$id:term, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval,
      r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, regFp, regHp, Fits, Nat.add_assoc]
    have hw0 : w ≠ 0 := fun hw => by rw [hw] at $h:ident; simp at $h:ident
    repeat' apply And.intro
    all_goals first | exact hw0 | omega))

theorem fillBody_exec (c : RAMCfg numRegs) :
    (execs fillBody c).data.mem = Function.update c.data.mem
      (c.data.regs regHp + c.data.regs r6) (c.data.mem (c.data.mem (c.data.regs r8 + c.data.regs r6))) ∧
    (execs fillBody c).data.regs regFp = c.data.regs regFp ∧
    (execs fillBody c).data.regs regHp = c.data.regs regHp + c.data.regs r6 ∧
    (execs fillBody c).data.regs r3 = c.data.regs r3 ∧
    (execs fillBody c).data.regs r5 = c.data.regs r5 ∧
    (execs fillBody c).data.regs r6 = c.data.regs r6 ∧
    (execs fillBody c).data.regs r7 = c.data.mem (c.data.mem (c.data.regs r8 + c.data.regs r6)) ∧
    (execs fillBody c).data.regs r8 = c.data.mem (c.data.regs r8 + c.data.regs r6) ∧
    (execs fillBody c).data.regs r12 = c.data.regs r12 ∧
    (execs fillBody c).queries = c.queries := by lm_exec fillBody

theorem fillBody_safe (c : RAMCfg numRegs) (hr8 : Fits w (c.data.regs r8 + c.data.regs r6))
    (hhp : Fits w (c.data.regs regHp + c.data.regs r6)) : SafeAll w fillBody c := by
  simp only [Fits, regHp] at hr8 hhp
  simp [fillBody, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval, r6, r7, r8, regHp, Fits]
  exact ⟨hr8, hhp⟩

theorem initDW_exec (c : RAMCfg numRegs) :
    (execs initDW c).data.mem = Function.update (Function.update c.data.mem
      (c.data.regs r3) (c.data.regs regHp)) (c.data.regs r5 + c.data.regs r6) (c.data.regs r7) ∧
    (execs initDW c).data.regs regFp = c.data.regs regFp ∧
    (execs initDW c).data.regs regHp = c.data.regs regHp ∧
    (execs initDW c).queries = c.queries := by lm_exec initDW

theorem initDW_safe (c : RAMCfg numRegs) (hr5 : Fits w (c.data.regs r5 + c.data.regs r6)) :
    SafeAll w initDW c := by
  simpa [initDW, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval, r3, r5, r6, r7, regHp] using hr5

theorem mapEntry_exec (K dst : Nat) (c : RAMCfg numRegs) :
    (execs (mapEntry K dst) c).data.mem = c.data.mem ∧
    (execs (mapEntry K dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (mapEntry K dst) c).data.regs regHp = c.data.regs regHp ∧
    (execs (mapEntry K dst) c).data.regs r2 = c.data.regs regFp + dst ∧
    (execs (mapEntry K dst) c).data.regs r6 = 1 ∧
    (execs (mapEntry K dst) c).data.regs r8 = c.data.mem (c.data.regs regFp + dst) ∧
    (execs (mapEntry K dst) c).data.regs r9 = 0 ∧
    (execs (mapEntry K dst) c).data.regs r12 = K - (K - c.data.mem (c.data.mem (c.data.regs regFp + dst))) ∧
    (execs (mapEntry K dst) c).queries = c.queries := by lm_exec mapEntry

theorem mapEntry_safe (K dst : Nat) (c : RAMCfg numRegs) (hdst : Fits w dst) (hone : Fits w 1)
    (hK : Fits w K) (hslot : Fits w (c.data.regs regFp + dst)) : SafeAll w (mapEntry K dst) c := by
  simp only [Fits, regFp] at hdst hone hK hslot; lm_safe_one mapEntry, hone

theorem mapFillPre_exec (c : RAMCfg numRegs) :
    (execs mapFillPre c).data.mem = Function.update (Function.update (Function.update c.data.mem
      (c.data.regs r2) (c.data.regs r9)) (c.data.regs regHp) (c.data.regs r12))
      ((c.data.regs r2 + c.data.regs r6) + c.data.regs r6) (c.data.regs regHp) ∧
    (execs mapFillPre c).data.regs regFp = c.data.regs regFp ∧
    (execs mapFillPre c).data.regs regHp = c.data.regs regHp ∧
    (execs mapFillPre c).data.regs r3 = c.data.regs r2 + c.data.regs r6 ∧
    (execs mapFillPre c).data.regs r5 = (c.data.regs r2 + c.data.regs r6) + c.data.regs r6 ∧
    (execs mapFillPre c).data.regs r6 = c.data.regs r6 ∧
    (execs mapFillPre c).data.regs r8 = c.data.regs r8 ∧
    (execs mapFillPre c).data.regs r12 = c.data.regs regHp + c.data.regs r12 ∧
    (execs mapFillPre c).queries = c.queries := by lm_exec mapFillPre

theorem mapFillPre_safe (c : RAMCfg numRegs)
    (h5 : Fits w ((c.data.regs r2 + c.data.regs r6) + c.data.regs r6))
    (hhp : Fits w (c.data.regs regHp + c.data.regs r12)) : SafeAll w mapFillPre c := by
  simp only [Fits, r2, r6, r12, regHp] at h5 hhp
  simp [mapFillPre, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r5, r6, r9, r12, regHp, Fits]
  exact ⟨by omega, h5, hhp⟩

theorem mapPost_exec (dst : Nat) (c : RAMCfg numRegs) :
    (execs (mapPost dst) c).data.mem =
      Function.update (Function.update (Function.update (Function.update (Function.update c.data.mem
        (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 4))))
        (c.data.regs regHp + 1) (c.data.mem (c.data.regs regFp + dst)))
        (c.data.regs regFp + dst) (c.data.regs regHp))
        (c.data.regs regFp + (dst + 1)) (c.data.mem (c.data.regs regFp + (dst + 1)) - 1))
        (c.data.regs regFp + (dst + 3)) (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) - 1)) ∧
    (execs (mapPost dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (mapPost dst) c).data.regs regHp = c.data.regs regHp + 2 ∧
    (execs (mapPost dst) c).data.regs r2 = c.data.regs regFp + dst ∧
    (execs (mapPost dst) c).data.regs r6 = 1 ∧
    (execs (mapPost dst) c).data.regs r9 = c.data.regs regHp ∧
    (execs (mapPost dst) c).data.regs r10 = c.data.mem (c.data.regs regFp + (dst + 2)) ∧
    (execs (mapPost dst) c).data.regs r11 = c.data.mem (c.data.regs regFp + (dst + 1)) - 1 ∧
    (execs (mapPost dst) c).data.regs r12 = c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) - 1) ∧
    (execs (mapPost dst) c).queries = c.queries := by lm_exec mapPost

theorem mapPost_safe (dst : Nat) (c : RAMCfg numRegs) (hdst : Fits w dst) (hone : Fits w 1)
    (h4 : Fits w (c.data.regs regFp + (dst + 4))) (hptr : Fits w (c.data.mem (c.data.regs regFp + (dst + 1))))
    (hhp : Fits w (c.data.regs regHp + 2)) : SafeAll w (mapPost dst) c := by
  simp only [Fits, regFp, regHp] at hdst hone h4 hptr hhp; lm_safe_one mapPost, hone

theorem mapExit_exec (c : RAMCfg numRegs) :
    (execs mapExit c).data.mem =
      Function.update (Function.update (Function.update c.data.mem
        (c.data.regs regHp) (c.data.regs r12))
        (c.data.regs regHp + c.data.regs r6) (c.data.regs r9))
        (c.data.regs r2) (c.data.regs regHp) ∧
    (execs mapExit c).data.regs regFp = c.data.regs regFp ∧
    (execs mapExit c).data.regs regHp = (c.data.regs regHp + c.data.regs r6) + c.data.regs r6 ∧
    (execs mapExit c).queries = c.queries := by lm_exec mapExit

theorem mapExit_safe (c : RAMCfg numRegs)
    (hhp : Fits w ((c.data.regs regHp + c.data.regs r6) + c.data.regs r6)) : SafeAll w mapExit c := by
  simp only [Fits, r6, regHp] at hhp
  simp [mapExit, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r6, r7, r9, r12, regHp, Fits]
  exact ⟨by omega, hhp⟩

theorem foldrEntry_exec (K dst : Nat) (c : RAMCfg numRegs) :
    (execs (foldrEntry K dst) c).data.mem = c.data.mem ∧
    (execs (foldrEntry K dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (foldrEntry K dst) c).data.regs regHp = c.data.regs regHp ∧
    (execs (foldrEntry K dst) c).data.regs r3 = c.data.regs regFp + (dst + 1) ∧
    (execs (foldrEntry K dst) c).data.regs r6 = 1 ∧
    (execs (foldrEntry K dst) c).data.regs r8 = c.data.mem (c.data.regs regFp + (dst + 1)) ∧
    (execs (foldrEntry K dst) c).data.regs r12 = K - (K - c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)))) ∧
    (execs (foldrEntry K dst) c).queries = c.queries := by lm_exec foldrEntry

theorem foldrEntry_safe (K dst : Nat) (c : RAMCfg numRegs) (hdst : Fits w dst) (hone : Fits w 1)
    (hK : Fits w K) (h1 : Fits w (c.data.regs regFp + (dst + 1))) : SafeAll w (foldrEntry K dst) c := by
  simp only [Fits, regFp] at hdst hone hK h1; lm_safe_one foldrEntry, hone

theorem foldrFillPre_exec (c : RAMCfg numRegs) :
    (execs foldrFillPre c).data.mem = Function.update c.data.mem (c.data.regs r3 + c.data.regs r6) (c.data.regs regHp) ∧
    (execs foldrFillPre c).data.regs regFp = c.data.regs regFp ∧
    (execs foldrFillPre c).data.regs regHp = c.data.regs regHp ∧
    (execs foldrFillPre c).data.regs r3 = c.data.regs r3 ∧
    (execs foldrFillPre c).data.regs r5 = c.data.regs r3 + c.data.regs r6 ∧
    (execs foldrFillPre c).data.regs r6 = c.data.regs r6 ∧
    (execs foldrFillPre c).data.regs r8 = c.data.regs r8 ∧
    (execs foldrFillPre c).data.regs r12 = c.data.regs regHp + c.data.regs r12 ∧
    (execs foldrFillPre c).queries = c.queries := by lm_exec foldrFillPre

theorem foldrFillPre_safe (c : RAMCfg numRegs) (hr5 : Fits w (c.data.regs r3 + c.data.regs r6))
    (hhp : Fits w (c.data.regs regHp + c.data.regs r12)) : SafeAll w foldrFillPre c := by
  simp only [Fits, r3, r6, r12, regHp] at hr5 hhp
  simp [foldrFillPre, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval, r3, r5, r6, r12, regHp, Fits]
  exact ⟨hr5, hhp⟩

theorem foldrPost_exec (dst : Nat) (c : RAMCfg numRegs) :
    (execs (foldrPost dst) c).data.mem =
      Function.update (Function.update (Function.update c.data.mem
        (c.data.regs regFp + dst) (c.data.mem (c.data.regs regFp + (dst + 4))))
        (c.data.regs regFp + (dst + 1)) (c.data.mem (c.data.regs regFp + (dst + 1)) - 1))
        (c.data.regs regFp + (dst + 3)) (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) - 1)) ∧
    (execs (foldrPost dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (foldrPost dst) c).data.regs regHp = c.data.regs regHp ∧
    (execs (foldrPost dst) c).data.regs r10 = c.data.mem (c.data.regs regFp + (dst + 2)) ∧
    (execs (foldrPost dst) c).data.regs r11 = c.data.mem (c.data.regs regFp + (dst + 1)) - 1 ∧
    (execs (foldrPost dst) c).queries = c.queries := by lm_exec foldrPost

theorem foldrPost_safe (dst : Nat) (c : RAMCfg numRegs) (hdst : Fits w dst) (hone : Fits w 1)
    (h4 : Fits w (c.data.regs regFp + (dst + 4))) (hptr : Fits w (c.data.mem (c.data.regs regFp + (dst + 1)))) :
    SafeAll w (foldrPost dst) c := by
  simp only [Fits, regFp] at hdst hone h4 hptr; lm_safe_one foldrPost, hone

end Code

/-! ## List, chain, and cost helpers -/

section Helpers

variable {α β : Type}

theorem sum_map_add_const (f : α → Nat) (k : Nat) :
    ∀ l : List α, (l.map (fun x => f x + k)).sum = (l.map f).sum + k * l.length
  | [] => by simp
  | _ :: xs => by simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_add_const f k xs, Nat.mul_succ]; omega

theorem sum_map_const (k : Nat) : ∀ l : List α, (l.map (fun _ => k)).sum = k * l.length
  | [] => by simp
  | _ :: xs => by simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_const k xs, Nat.mul_succ]; omega

theorem sum_map_le_linear {f g : α → Nat} {c : Nat} :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ c + g x) → (xs.map f).sum ≤ c * xs.length + (xs.map g).sum
  | [], _ => by simp
  | x :: xs, h => by
      have := h x (by simp); have := sum_map_le_linear xs (fun y hy => h y (by simp [hy]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; omega

theorem sum_map_le_of_le {f g : α → Nat} :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum
  | [], _ => by simp
  | x :: xs, h => by
      have := h x (by simp); have := sum_map_le_of_le xs (fun y hy => h y (by simp [hy]))
      simp only [List.map_cons, List.sum_cons]; omega

theorem sum_map_take_le (f : α → Nat) : ∀ (l : List α) (k : Nat), ((l.take k).map f).sum ≤ (l.map f).sum
  | [], _ | _ :: _, 0 => by simp
  | _ :: xs, k + 1 => by simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; have := sum_map_take_le f xs k; omega

theorem drop_zipIdx {l : List α} {k : Nat} {y : α × Nat} {ys : List (α × Nat)}
    (h : l.zipIdx.drop k = y :: ys) :
    ∃ hk : k < l.length, y = (l[k], k) ∧ l.zipIdx.drop (k + 1) = ys := by
  have hk : k < l.zipIdx.length := by by_contra hc; rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h
  rw [List.drop_eq_getElem_cons hk] at h; obtain ⟨h1, h2⟩ := List.cons_eq_cons.mp h
  exact ⟨by simpa using hk, by rw [← h1, List.getElem_zipIdx]; simp, h2⟩

theorem drop_range {n k m : Nat} {ms : List Nat} (h : (List.range n).drop k = m :: ms) :
    k < n ∧ m = k ∧ (List.range n).drop (k + 1) = ms := by
  have hk : k < (List.range n).length := by by_contra hc; rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h
  rw [List.drop_eq_getElem_cons hk] at h; obtain ⟨h1, h2⟩ := List.cons_eq_cons.mp h
  exact ⟨by simpa using hk, by simpa using h1.symm, h2⟩

theorem drop_rev_step (l : List α) {m : Nat} (hm : m < l.length) :
    l.drop (l.length - (m + 1)) = l[l.length - 1 - m]'(by omega) :: l.drop (l.length - m) := by
  rw [show l.length - (m + 1) = l.length - 1 - m by omega, show l.length - m = (l.length - 1 - m) + 1 by omega]
  exact List.drop_eq_getElem_cons (by omega)

theorem mem_zipIdx_snd_lt {l : List α} {y : α × Nat} (hy : y ∈ l.zipIdx) : y.2 < l.length := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy; simp only [List.length_zipIdx] at hi; simpa using hi

theorem rev_zipIdx_sum_foldrX (step : α → β → β) (g : α → β → Nat) :
    ∀ (l : List α) (z : β),
      (l.reverse.zipIdx.map (fun y => g y.1 ((l.drop (l.length - y.2)).foldr step z))).sum =
        foldrX step g l z
  | [], _ => by simp [foldrX]
  | x :: xs, z => by
      simp only [List.reverse_cons, List.zipIdx_append, List.length_reverse, List.zipIdx_cons,
        List.zipIdx_nil, Nat.add_zero, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]
      have hmap : xs.reverse.zipIdx.map (fun y => g y.1 (((x :: xs).drop ((x :: xs).length - y.2)).foldr step z)) =
          xs.reverse.zipIdx.map (fun y => g y.1 ((xs.drop (xs.length - y.2)).foldr step z)) :=
        List.map_congr_left (fun y hy => by
          have hlt := mem_zipIdx_snd_lt hy; simp only [List.length_reverse] at hlt
          rw [show (x :: xs).length - y.2 = (xs.length - y.2) + 1 by simp; omega, List.drop_succ_cons])
      rw [hmap, show (x :: xs).drop ((x :: xs).length - (0 + xs.length)) = xs by rw [show (x :: xs).length - (0 + xs.length) = 1 by simp]; rfl,
        rev_zipIdx_sum_foldrX step g xs z, foldrX]; omega

theorem foldrX_add_const (step : α → β → β) (g : α → β → Nat) (c : Nat) :
    ∀ (l : List α) (z : β), foldrX step (fun x acc => g x acc + c) l z = foldrX step g l z + c * l.length
  | [], _ => by simp [foldrX]
  | _ :: xs, z => by simp only [foldrX, List.length_cons, foldrX_add_const step g c xs z, Nat.mul_succ]; omega

theorem foldrX_le_of_le (step : α → β → β) {g1 g2 : α → β → Nat} (hle : ∀ x acc, g1 x acc ≤ g2 x acc) :
    ∀ (l : List α) (z : β), foldrX step g1 l z ≤ foldrX step g2 l z
  | [], _ => by simp [foldrX]
  | x :: xs, z => by simp only [foldrX]; have := hle x (xs.foldr step z); have := foldrX_le_of_le step hle xs z; omega

theorem foldrX_le_linear (step : α → β → β) {g X : α → β → Nat} {c : Nat}
    (hle : ∀ x acc, g x acc ≤ c + X x acc) :
    ∀ (l : List α) (z : β), foldrX step g l z ≤ c * l.length + foldrX step X l z
  | [], _ => by simp [foldrX]
  | x :: xs, z => by
      simp only [foldrX, List.length_cons, Nat.mul_succ]
      have := hle x (xs.foldr step z); have := foldrX_le_linear step hle xs z; omega

end Helpers

/-! ## Chain representation and shared loop combinators -/

section Chain

variable {S : Sig}

theorem agree_of_mid {dst room s hb : Nat} {c₀ c : RAMCfg numRegs} (h : Mid dst room s c₀ c)
    (hw : c₀.data.regs regFp + dst + room ≤ hb) :
    AgreeOn hb (c₀.data.regs regHp) c₀.data.mem c.data.mem :=
  fun a _ h2 => h.2.2.2 a h2 (Or.inr (by omega))

/-- A chain of `ys.length` cons cells `[head, next]` starting at `ch`, inside `[hb, hp)`. -/
@[expose] def ChainCells (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hb hp : Nat)
    (mem : Nat → Nat) (u : Ty S) (ys : List u.denote) (ch : Nat) : Prop :=
  ∀ k (hk : k < ys.length),
    hb ≤ cellPtr mem ch k ∧ cellPtr mem ch k + 2 ≤ hp ∧
    Repr w enc hb hp mem u (ys.get ⟨k, hk⟩) (mem (cellPtr mem ch k))

theorem chainCells_nil (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hb hp : Nat)
    (mem : Nat → Nat) (u : Ty S) (ch : Nat) : ChainCells w enc hb hp mem u [] ch :=
  fun _ hk => absurd hk (Nat.not_lt_zero _)

theorem chainCells_transfer (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    {hb hp hp' : Nat} {mem mem' : Nat → Nat} {u : Ty S} {ys : List u.denote} {ch : Nat}
    (hc : ChainCells w enc hb hp mem u ys ch) (hag : AgreeOn hb hp mem mem') (hhp : hp ≤ hp') :
    ChainCells w enc hb hp' mem' u ys ch := fun k hk => by
  have hcp := cellPtr_congr hag ch k (fun j hj => ⟨(hc j (by omega)).1, (hc j (by omega)).2.1⟩)
  obtain ⟨h1, h2, h3⟩ := hc k hk
  rw [hcp]; exact ⟨h1, by omega, by rw [hag _ h1 (by omega)]; exact Repr_transfer w enc hag hhp u _ _ h3⟩

theorem chainCells_cons (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    {hb hp hp' : Nat} {mem mem' : Nat → Nat} {u : Ty S} {a : u.denote} {ys : List u.denote}
    {val ch z : Nat} (hc : ChainCells w enc hb hp mem u ys ch)
    (ha : Repr w enc hb hp mem u a val) (hag : AgreeOn hb hp mem mem')
    (hbh : hb ≤ hp) (hz : hp ≤ z) (hz2 : z + 2 ≤ hp')
    (hz0 : mem' z = val) (hz1 : mem' (z + 1) = ch) :
    ChainCells w enc hb hp' mem' u (a :: ys) z := by
  have hc' := chainCells_transfer w enc (hp' := hp') hc hag (by omega)
  intro k hk; cases k with
  | zero => simp only [cellPtr]; exact ⟨by omega, hz2, by rw [hz0]; exact Repr_transfer w enc hag (by omega) u a val ha⟩
  | succ k => rw [show cellPtr mem' z (k + 1) = cellPtr mem' ch k by simp [cellPtr, hz1]]; simpa using hc' k (by simp at hk; omega)

theorem repr_of_chainCells (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    {hb hp hp' : Nat} {mem mem' : Nat → Nat} {u : Ty S} {ys : List u.denote} {ch x : Nat}
    (hc : ChainCells w enc hb hp mem u ys ch) (hag : AgreeOn hb hp mem mem')
    (hb0 : 0 < hb) (hbh : hb ≤ hp) (hx : hp ≤ x) (hx2 : x + 2 ≤ hp')
    (hfit : Fits w ys.length) (hx0 : mem' x = ys.length) (hx1 : mem' (x + 1) = ch) :
    Repr w enc hb hp' mem' (.list u) ys x :=
  ⟨by omega, by omega, hx2, hx0, hfit, fun k hk => by rw [hx1]; exact chainCells_transfer w enc hc hag (by omega) k hk⟩

private theorem brSkip_true {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    {o L : Nat} (cond : RAMCond numRegs) (hbr : p[o]? = some (.branch cond (o + L))) (hL : 1 ≤ L) :
    BlockSpec (spec := spec) w M p o L (fun c => condHolds c cond = true)
      (fun c c' => c' = goto c (o + L) ∧ True) 1 (fun c => pure (some (goto c (o + L)))) := by
  have h1 : CodeSpec (spec := spec) w M p o (o + 1) (fun c => c.pc = o ∧ condHolds c cond = true)
      (fun c c' => c' = goto c (o + L)) 1 (fun c => pure (some (goto c (o + L)))) :=
    ((spec_branch (spec := spec) (w := w) (M := M) (p := p) (o := o) cond (o + L) hbr (by omega)).mono
      (fun _ h => h.1) (fun _ _ h h' => by subst h'; simp [h.2]) le_rfl).congr_f (fun _ h => by simp [h.2])
  exact (h1.widen (lo := o) (hi := o + L) ⟨le_rfl, by omega⟩
    (fun _ _ _ h => by subst h; rintro ⟨-, h2⟩; simp only [goto_pc] at h2; omega)).mono
    (fun _ h => h) (fun _ _ _ h => ⟨by subst h; simp only [goto_pc], h, trivial⟩) le_rfl

private theorem brSkip_false {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    {o tgt : Nat} (cond : RAMCond numRegs) (hbr : p[o]? = some (.branch cond tgt)) (ht : tgt ≠ o) :
    BlockSpec (spec := spec) w M p o 1 (fun c => condHolds c cond = false)
      (fun c c' => c' = goto c (o + 1) ∧ True) 1 (fun c => pure (some (goto c (o + 1)))) :=
  ((spec_branch (spec := spec) (w := w) (M := M) (p := p) (o := o) cond tgt hbr ht).mono
    (fun _ h => h.1) (fun _ _ h h' => by subst h'; simp [h.2]) le_rfl).congr_f (fun _ h => by simp [h.2])

private theorem backDW_spec {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    {α : Type} {oB lb H0 : Nat} {Ls : List α} {y : α × Nat} {ys : List (α × Nat)}
    (G : α × Nat → RAMCfg numRegs → RAMCfg numRegs) (tStep : α × Nat → Nat)
    (St : Nat → RAMCfg numRegs → Prop) (Ex : Nat → RAMCfg numRegs → Prop) (Exit : RAMCfg numRegs → Prop)
    (hbr : p[oB + lb]? = some (.branch (.lt r10 r11) oB)) (hlb : 0 < lb)
    (hBody : ∀ y ys, BlockSpec (spec := spec) w M p oB lb
      (fun c => Ls.reverse.zipIdx.drop y.2 = y :: ys ∧ St y.2 c)
      (fun c c' => c' = G y c ∧ Ls.reverse.zipIdx.drop (y.2 + 1) = ys ∧ y.2 < Ls.reverse.length ∧
        St (y.2 + 1) c' ∧ Ex (y.2 + 1) c' ∧ c'.data.regs r10 = H0 ∧ c'.data.regs r11 = H0 + (Ls.length - (y.2 + 1)))
      (tStep y) (fun c => pure (some (G y c))))
    (hExit : ∀ c, St Ls.length c → Ex Ls.length c → Exit (goto c (oB + (lb + 1))))
    (hSt_goto : ∀ m c pc', St m c → St m (goto c pc')) :
    BlockSpec (spec := spec) w M p oB (lb + 1)
      (fun c => Ls.reverse.zipIdx.drop y.2 = y :: ys ∧ St y.2 c)
      (fun c c' => c' = dwFn oB (oB + (lb + 1)) G y ys c ∧ Exit c')
      (dwTime tStep y ys) (fun c => pure (some (dwFn oB (oB + (lb + 1)) G y ys c))) :=
  dw_det (spec := spec) (w := w) (M := M) (p := p) (o := oB) (lb := lb) (.lt r10 r11) G tStep
    (fun y ys c => Ls.reverse.zipIdx.drop y.2 = y :: ys ∧ St y.2 c)
    (fun y ys c => Ls.reverse.zipIdx.drop (y.2 + 1) = ys ∧ y.2 < Ls.reverse.length ∧
      St (y.2 + 1) c ∧ Ex (y.2 + 1) c ∧ c.data.regs r10 = H0 ∧ c.data.regs r11 = H0 + (Ls.length - (y.2 + 1)))
    Exit hbr hlb hBody
    (fun y c ⟨hd, hm, hst, hex, gr10, gr11⟩ => by
      have hnle : Ls.length ≤ y.2 + 1 := by have := congrArg List.length hd; simp at this; omega
      have heq : y.2 + 1 = Ls.length := by simp only [List.length_reverse] at hm; omega
      rw [heq] at hst hex; exact ⟨by simp [condHolds, gr10, gr11, heq], hExit c hst hex⟩)
    (fun y z zs c ⟨hd, _, hst, _, gr10, gr11⟩ => by
      obtain ⟨hm', hz', -⟩ := drop_zipIdx hd; simp only [List.length_reverse] at hm'
      refine ⟨by simp [condHolds, gr10, gr11]; omega, ?_⟩
      show Ls.reverse.zipIdx.drop z.2 = z :: zs ∧ St z.2 (goto c oB)
      rw [congrArg Prod.snd hz']; exact ⟨hd, hSt_goto _ c oB hst⟩) ys y

private theorem gen_cost_aux {B c0 K fc : Nat} (hBc : c0 ≤ B) {n : Nat} (hn : n ≤ K) :
    (B * fc + c0) * n ≤ B * (K * (fc + 1)) :=
  calc (B * fc + c0) * n ≤ (B * (fc + 1)) * K := Nat.mul_le_mul (by rw [Nat.mul_add, Nat.mul_one]; omega) hn
    _ = B * (K * (fc + 1)) := by rw [Nat.mul_comm _ K, Nat.mul_left_comm]

local macro "sp_tac" : tactic =>
  `(tactic| (simp only [SmallP, SmallF, List.cons_append, List.nil_append, List.append_assoc,
      true_and, and_true] <;> omega))

end Chain

/-! ## Shared forward array-fill loop (`fillBody`) -/

section Fill

variable {S : Sig} {w : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs}

/-- Word stored in cell `k` of the list whose header at `c₁` is `hdr`. -/
@[expose] def cellWord (mem : Nat → Nat) (hdr k : Nat) : Nat :=
  mem (cellPtr mem (mem (hdr + 1)) k)

/-- Cursor `r8` before iteration `k` of `fillBody`. -/
@[expose] def fillCur (mem : Nat → Nat) (hdr : Nat) : Nat → Nat
  | 0 => hdr
  | k + 1 => cellPtr mem (mem (hdr + 1)) k

theorem fillCur_next (mem : Nat → Nat) (hdr k : Nat) :
    mem (fillCur mem hdr k + 1) = fillCur mem hdr (k + 1) := by
  cases k with | zero => rfl | succ j => simp [fillCur, cellPtr_succ]

/-- Deterministic model of the `fillBody` loop for `n` items starting at `oF`. -/
@[expose] def fillG (oF n : Nat) (c : RAMCfg numRegs) : RAMCfg numRegs :=
  match List.range n with
  | [] => c
  | k0 :: ks => dwFn oF (oF + 6) (fun _ => execs fillBody) k0 ks c

/-- Running `fillBody` + `branch (regHp < r12) oF` copies the first `n` cell words to `H₀ + 1 .. H₀ + n`. -/
theorem fill_spec {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {t : Ty S}
    {hb oF hdr n : Nat} {L : List t.denote} (c₁ c₀ : RAMCfg numRegs)
    (hbody : BlockAt p oF fillBody)
    (hbr : p[oF + 5]? = some (.branch (.lt regHp r12) oF))
    (hrL : Repr w enc hb (c₁.data.regs regHp) c₁.data.mem (.list t) L hdr)
    (hn1 : 1 ≤ n) (hnL : n ≤ L.length)
    (hhp0 : c₀.data.regs regHp = c₁.data.regs regHp)
    (hr6 : c₀.data.regs r6 = 1) (hr8 : c₀.data.regs r8 = hdr)
    (hr12 : c₀.data.regs r12 = c₁.data.regs regHp + n)
    (hag : AgreeOn hb (c₁.data.regs regHp) c₁.data.mem c₀.data.mem)
    (hfit : Fits w (c₁.data.regs regHp + n)) :
    BlockSpec (spec := spec) w M p oF 6 (fun c => c = c₀)
      (fun c c' => c' = fillG oF n c ∧ c'.queries = c₀.queries ∧
        c'.data.regs regFp = c₀.data.regs regFp ∧ c'.data.regs regHp = c₁.data.regs regHp + n ∧
        c'.data.regs r3 = c₀.data.regs r3 ∧ c'.data.regs r5 = c₀.data.regs r5 ∧
        c'.data.regs r6 = 1 ∧ c'.data.regs r7 = cellWord c₁.data.mem hdr (n - 1) ∧
        (∀ a, a ≤ c₁.data.regs regHp → c'.data.mem a = c₀.data.mem a) ∧
        (∀ j, j < n → c'.data.mem (c₁.data.regs regHp + 1 + j) = cellWord c₁.data.mem hdr j))
      (6 * n) (fun c => pure (some (fillG oF n c))) := by
  set H0 := c₁.data.regs regHp
  obtain ⟨_, hLb, hLp, _, _, hcells⟩ := hrL
  have hcurB : ∀ k, k < n → hb ≤ fillCur c₁.data.mem hdr k ∧ fillCur c₁.data.mem hdr k + 2 ≤ H0 := fun k hk => by
    cases k with | zero => exact ⟨hLb, hLp⟩ | succ j => exact ⟨(hcells j (by omega)).1, (hcells j (by omega)).2.1⟩
  cases hr : List.range n with
  | nil => have := congrArg List.length hr; simp at this; omega
  | cons k0 ks =>
      obtain ⟨_, hk0, _⟩ := drop_range (k := 0) (by simpa using hr)
      let Inv : Nat → List Nat → RAMCfg numRegs → Prop := fun k ks c =>
        (List.range n).drop k = k :: ks ∧ c.queries = c₀.queries ∧ c.data.regs regFp = c₀.data.regs regFp ∧
        c.data.regs regHp = H0 + k ∧ c.data.regs r3 = c₀.data.regs r3 ∧ c.data.regs r5 = c₀.data.regs r5 ∧
        c.data.regs r6 = 1 ∧ c.data.regs r8 = fillCur c₁.data.mem hdr k ∧ c.data.regs r12 = H0 + n ∧
        (∀ a, a ≤ H0 → c.data.mem a = c₀.data.mem a) ∧
        (∀ j, j < k → c.data.mem (H0 + 1 + j) = cellWord c₁.data.mem hdr j)
      let J : Nat → List Nat → RAMCfg numRegs → Prop := fun k ks c =>
        (List.range n).drop (k + 1) = ks ∧ k < n ∧ c.queries = c₀.queries ∧ c.data.regs regFp = c₀.data.regs regFp ∧
        c.data.regs regHp = H0 + (k + 1) ∧ c.data.regs r3 = c₀.data.regs r3 ∧ c.data.regs r5 = c₀.data.regs r5 ∧
        c.data.regs r6 = 1 ∧ c.data.regs r7 = cellWord c₁.data.mem hdr k ∧
        c.data.regs r8 = fillCur c₁.data.mem hdr (k + 1) ∧ c.data.regs r12 = H0 + n ∧
        (∀ a, a ≤ H0 → c.data.mem a = c₀.data.mem a) ∧
        (∀ j, j < k + 1 → c.data.mem (H0 + 1 + j) = cellWord c₁.data.mem hdr j)
      have hS := straight_det (spec := spec) (w := w) (M := M) fillBody hbody
      simp only [fillBody_length] at hS
      have hdw := dw_det (spec := spec) (w := w) (M := M) (p := p) (o := oF) (lb := 5)
        (.lt regHp r12) (fun _ => execs fillBody) (fun _ => 5) Inv J
        (fun c => c.queries = c₀.queries ∧ c.data.regs regFp = c₀.data.regs regFp ∧ c.data.regs regHp = H0 + n ∧
          c.data.regs r3 = c₀.data.regs r3 ∧ c.data.regs r5 = c₀.data.regs r5 ∧ c.data.regs r6 = 1 ∧
          c.data.regs r7 = cellWord c₁.data.mem hdr (n - 1) ∧
          (∀ a, a ≤ H0 → c.data.mem a = c₀.data.mem a) ∧
          (∀ j, j < n → c.data.mem (H0 + 1 + j) = cellWord c₁.data.mem hdr j))
        hbr (by omega)
        (fun k ks => hS.mono
          (fun c ⟨hpc, hd, _, _, hhp, _, _, e6, e8, _, _, _⟩ => by
            obtain ⟨hkn, _, _⟩ := drop_range hd; obtain ⟨_, hc2⟩ := hcurB k hkn
            exact ⟨hpc, fillBody_safe c (by rw [e8, e6]; unfold Fits at hfit ⊢; omega) (by rw [hhp, e6]; unfold Fits at hfit ⊢; omega)⟩)
          (by rintro c _ ⟨_, hd, hq, hfp, hhp, e3, e5, e6, e8, e12, hle, hj⟩ ⟨hpc, rfl, -⟩
              obtain ⟨hkn, _, hdrop⟩ := drop_range hd; obtain ⟨hc1, hc2⟩ := hcurB k hkn
              obtain ⟨p1, p2, _⟩ := hcells k (by omega)
              obtain ⟨fm, ffp, fhp, f3, f5, f6, f7, f8, f12, fq⟩ := fillBody_exec c
              have hptr1 : c.data.mem (c.data.regs r8 + c.data.regs r6) = fillCur c₁.data.mem hdr (k + 1) := by
                rw [e8, e6, hle _ (by omega), hag _ (by omega) (by omega), fillCur_next c₁.data.mem hdr k]
              have hval : c.data.mem (c.data.mem (c.data.regs r8 + c.data.regs r6)) = cellWord c₁.data.mem hdr k := by
                rw [hptr1]; simp only [fillCur]; rw [hle _ (by omega), hag _ p1 (by omega)]; rfl
              refine ⟨hpc, rfl, hdrop, hkn, fq.trans hq, ffp.trans hfp, by rw [fhp, hhp, e6, Nat.add_assoc],
                f3.trans e3, f5.trans e5, f6.trans e6, by rw [f7, hval], by rw [f8, hptr1], f12.trans e12,
                fun a ha => by rw [fm, hhp, e6, Function.update_of_ne (by omega), hle a ha], fun j hjk => ?_⟩
              rw [fm, hval, hhp, e6]
              by_cases hjeq : j = k
              · subst hjeq; rw [show H0 + 1 + j = H0 + j + 1 by omega, Function.update_self]
              · rw [Function.update_of_ne (by omega)]; exact hj j (by omega)) le_rfl)
        (fun k _ ⟨hd, hkn, hq, hfp, hhp, e3, e5, e6, e7, _, e12, hle, hj⟩ => by
          have hnle : n ≤ k + 1 := by have := congrArg List.length hd; simp at this; omega
          refine ⟨by simp [condHolds, hhp, e12]; omega, hq, hfp, by dsimp only [goto]; omega, e3, e5, e6,
            by rwa [show k = n - 1 by omega] at e7, hle, by rwa [show k + 1 = n by omega] at hj⟩)
        (fun k z zs _ ⟨hd, _, hq, hfp, hhp, e3, e5, e6, _, e8, e12, hle, hj⟩ => by
          obtain ⟨_, rfl, _⟩ := drop_range hd
          exact ⟨by simp [condHolds, hhp, e12]; omega, hd, hq, hfp, hhp, e3, e5, e6, e8, e12, hle, hj⟩) ks k0
      refine (hdw.congr_f (fun _ _ => by simp only [fillG, hr])).mono
        (fun _ ⟨hpc, hc⟩ => by
          subst hc; subst hk0
          exact ⟨hpc, by simpa using hr, rfl, rfl, by simpa using hhp0, rfl, rfl, hr6,
            by simpa [fillCur] using hr8, hr12, fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩)
        (by rintro _ _ ⟨_, rfl⟩ ⟨hpc, rfl, hF⟩; exact ⟨hpc, by simp only [fillG, hr], hF⟩) ?_
      rw [dwTime_eq, sum_map_const]; have := congrArg List.length hr; simp [List.length_cons] at this ⊢; omega

end Fill

/-! ## `mapB` loop state and step lemmas -/

section MapSteps

variable {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

/-- Time of the `mapB` tail after `l` evaluates into slot `dst`. -/
@[expose] def mapT {α : Type} (tf : α → Nat) (Ls : List α) : Nat := (Ls.map (fun x => tf x + 28)).sum + 24

/-- Heap words allocated relative to `c₁` before backwards iteration `m` of `mapB`. -/
@[expose] def mapPreAlloc {α : Type} (tf : α → Nat) (Ls : List α) (m : Nat) : Nat :=
  Ls.length + ((Ls.reverse.take m).map (fun x => tf x + 2)).sum

theorem mapPreAlloc_succ {α : Type} (tf : α → Nat) (Ls : List α) {m : Nat} (hm : m < Ls.reverse.length) :
    mapPreAlloc tf Ls (m + 1) = mapPreAlloc tf Ls m + (tf Ls.reverse[m] + 2) := by
  simp only [mapPreAlloc, List.take_add_one, List.getElem?_eq_getElem hm, Option.toList,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

theorem mapPreAlloc_add2_le {α : Type} (tf : α → Nat) (Ls : List α) (m : Nat) :
    mapPreAlloc tf Ls m + 2 ≤ mapT tf Ls := by
  have h1 := sum_map_take_le (fun x => tf x + 2) Ls.reverse m
  have h2 : (Ls.reverse.map (fun x => tf x + 2)).sum = (Ls.map (fun x => tf x + 2)).sum := by
    rw [List.map_reverse, List.sum_reverse]
  simp only [mapPreAlloc, mapT, sum_map_add_const] at h1 h2 ⊢; omega

/-- Fixed context at `c₁` (right after `l` evaluated into slot `dst`) for `mapB`. -/
@[expose] def MCtx {Γ : List (Ty S)} (ρ : Env Γ) (offs : Slots) (t : Ty S) (hb dst room K H : Nat)
    (c₁ : RAMCfg numRegs) (L Ls : List t.denote) (tf : t.denote → Nat) : Prop :=
  5 ≤ room ∧ FramePre w enc ρ offs hb dst room H c₁ ∧
  Repr w enc hb (c₁.data.regs regHp) c₁.data.mem (.list t) L (c₁.data.mem (c₁.data.regs regFp + dst)) ∧
  Fits w K ∧ Ls = L.take K ∧ mapT tf Ls ≤ H

/-- Backwards loop state of `mapB` after `m` items (`0 ≤ m ≤ Ls.length`, `1 ≤ Ls.length`). -/
@[expose] def MapSt (t u : Ty S) (hb dst room : Nat) (c₁ : RAMCfg numRegs) (Ls : List t.denote)
    (F : t.denote → u.denote) (tf : t.denote → Nat) (m : Nat) (c : RAMCfg numRegs) : Prop :=
  let H0 := c₁.data.regs regHp
  let hdr := c₁.data.mem (c₁.data.regs regFp + dst)
  c.queries = c₁.queries ∧ Mid dst room (mapPreAlloc tf Ls m) c₁ c ∧
  H0 + (Ls.length - m) ≤ c.data.regs regHp ∧
  ChainCells w enc hb (c.data.regs regHp) c.data.mem u ((Ls.drop (Ls.length - m)).map F)
    (c.data.mem (c.data.regs regFp + dst)) ∧
  c.data.mem H0 = Ls.length ∧
  (∀ j, j + 1 < Ls.length - m → c.data.mem (H0 + 1 + j) = cellWord c₁.data.mem hdr j) ∧
  c.data.mem (c.data.regs regFp + (dst + 2)) = H0 ∧
  (m < Ls.length →
    c.data.mem (c.data.regs regFp + (dst + 1)) = H0 + (Ls.length - m) ∧
    c.data.mem (c.data.regs regFp + (dst + 3)) = cellWord c₁.data.mem hdr (Ls.length - 1 - m))

/-- Common state at entry to `mapExit` (`o + ll + lf + 47`) for both `n = 0` and `n ≥ 1`. -/
@[expose] def MapExitPre (u : Ty S) (hb dst room : Nat) (c₁ : RAMCfg numRegs) (ys : List u.denote)
    (H : Nat) (c : RAMCfg numRegs) : Prop :=
  c.queries = c₁.queries ∧ Mid dst room (H - 2) c₁ c ∧
  c.data.regs r2 = c₁.data.regs regFp + dst ∧ c.data.regs r6 = 1 ∧ c.data.regs r12 = ys.length ∧
  ChainCells w enc hb (c.data.regs regHp) c.data.mem u ys (c.data.regs r9)

private theorem rev_elem_repr {t : Ty S} {hb dst room s hdr m K : Nat} {c₁ c : RAMCfg numRegs}
    {L Ls : List t.denote}
    (hrL : Repr w enc hb (c₁.data.regs regHp) c₁.data.mem (.list t) L hdr)
    (hLs : Ls = L.take K) (hmid : Mid dst room s c₁ c)
    (hwin : c₁.data.regs regFp + dst + room ≤ hb) (hm : m < Ls.reverse.length)
    (hslot : c.data.mem (c.data.regs regFp + (dst + 3)) = cellWord c₁.data.mem hdr (Ls.length - 1 - m)) :
    Repr w enc hb (c.data.regs regHp) c.data.mem t Ls.reverse[m] (c.data.mem (c.data.regs regFp + (dst + 3))) := by
  have hlenLs : Ls.length ≤ L.length := by rw [hLs]; simp
  have hjL : Ls.length - 1 - m < L.length := by simp at hm; omega
  obtain ⟨-, -, -, -, -, hcells⟩ := hrL
  rw [hslot, show Ls.reverse[m] = L.get ⟨Ls.length - 1 - m, hjL⟩ by
    rw [List.getElem_reverse]; simp only [List.get_eq_getElem, hLs, List.getElem_take]]
  exact Repr_transfer w enc (agree_of_mid hmid hwin) hmid.2.1 t _ _ (hcells _ hjL).2.2

/-- Precondition of body `f` at backwards step `m` (`y.1 = Ls.reverse[m]`). -/
theorem map_pre {Γ : List (Ty S)} {ρ : Env Γ} {offs : Slots} {t u : Ty S}
    {hb dst room K H : Nat} {c₁ c : RAMCfg numRegs} {L Ls : List t.denote}
    {F : t.denote → u.denote} {tf : t.denote → Nat} {m : Nat}
    (hctx : MCtx (w := w) (enc := enc) ρ offs t hb dst room K H c₁ L Ls tf)
    (hval : ∀ x ∈ Ls, ValFitsW w enc t x)
    (hst : MapSt (w := w) (enc := enc) t u hb dst room c₁ Ls F tf m c)
    (hm : m < Ls.reverse.length) :
    FramePre w enc (.cons Ls.reverse[m] ρ) ((dst + 3) :: offs) hb (dst + 4) (room - 4)
      (tf Ls.reverse[m]) c := by
  obtain ⟨hroom, hpre, hrL, -, hLs, hH⟩ := hctx; obtain ⟨-, hmid, -, -, -, -, -, hslots⟩ := hst
  have halloc : mapPreAlloc tf Ls m + (tf Ls.reverse[m] + 2) ≤ H := by
    rw [← mapPreAlloc_succ tf Ls hm]; exact le_trans (by have := mapPreAlloc_add2_le tf Ls (m + 1); omega) hH
  obtain ⟨hf, ho, hb0, hwin', hbh, hfit, henv⟩ := pre_of_mid (dst' := dst + 4) (room' := room - 4) hpre hmid (by omega) (by omega) (by omega)
  exact ⟨⟨rev_elem_repr hrL hLs hmid hpre.2.2.2.1 hm (hslots (by simpa using hm)).2, hf⟩,
    fun o' ho' => by rcases List.mem_cons.mp ho' with rfl | ho' <;> [omega; (have := ho o' ho'; omega)],
    hb0, hwin', hbh, by unfold Fits at hfit ⊢; omega, ⟨hval _ (List.mem_reverse.mp (List.getElem_mem hm)), henv⟩⟩

/-- One backwards step of `mapB`: body `f` into slot `dst + 4` followed by `mapPost dst`. -/
theorem map_step {Γ : List (Ty S)} {ρ : Env Γ} {offs : Slots} {t u : Ty S}
    {hb dst room K H : Nat} {c₁ c c' : RAMCfg numRegs} {L Ls : List t.denote}
    {F : t.denote → u.denote} {tf : t.denote → Nat} {m : Nat}
    (hctx : MCtx (w := w) (enc := enc) ρ offs t hb dst room K H c₁ L Ls tf)
    (hst : MapSt (w := w) (enc := enc) t u hb dst room c₁ Ls F tf m c)
    (hm : m < Ls.reverse.length) (hq : c'.queries = c.queries)
    (hd : FrameDiscipline w enc u hb (dst + 4) (room - 4) (tf Ls.reverse[m]) c (F Ls.reverse[m]) c') :
    let c'' := execs (mapPost dst) c'
    SafeAll w (mapPost dst) c' ∧
    MapSt (w := w) (enc := enc) t u hb dst room c₁ Ls F tf (m + 1) c'' ∧
    c''.data.regs r2 = c₁.data.regs regFp + dst ∧ c''.data.regs r6 = 1 ∧
    c''.data.regs r9 = c''.data.mem (c₁.data.regs regFp + dst) ∧
    c''.data.regs r10 = c₁.data.regs regHp ∧
    c''.data.regs r11 = c₁.data.regs regHp + (Ls.length - (m + 1)) ∧
    (m + 1 = Ls.length → c''.data.regs r12 = Ls.length) := by
  obtain ⟨hroom, hpre, -, -, -, hH⟩ := hctx
  obtain ⟨hq1, hmid, hhp_lo, hch, hmH0, hbuf, hslot2, hslots⟩ := hst
  have hmL : m < Ls.length := by simpa using hm
  obtain ⟨hslot1, hslot3⟩ := hslots hmL
  obtain ⟨hkf, hhf, hb0, hwin, hbh⟩ := pre_fits hpre
  set H0 := c₁.data.regs regHp; set fp := c₁.data.regs regFp
  have halloc : mapPreAlloc tf Ls (m + 1) + 2 ≤ H := le_trans (mapPreAlloc_add2_le tf Ls (m + 1)) hH
  have halloc_s := mapPreAlloc_succ tf Ls hm
  have hmd := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega)
  have hres := disc_repr hd
  have hfp_c : c.data.regs regFp = fp := hmid.1
  have hfp_c' : c'.data.regs regFp = fp := hmd.1.trans hfp_c
  rw [hfp_c] at hch hslot2 hslot1 hslot3
  have hkeep_slot : ∀ i, i < 4 → c'.data.mem (fp + (dst + i)) = c.data.mem (fp + (dst + i)) :=
    fun i hi => by rw [← hfp_c]; exact hd.2.2.2.2 _ (by omega) (Or.inl (by omega))
  have ks0 : c'.data.mem (fp + dst) = c.data.mem (fp + dst) := by simpa using hkeep_slot 0 (by omega)
  have ks1 := hkeep_slot 1 (by omega); have ks2 := hkeep_slot 2 (by omega)
  have hkeep_low : ∀ a, H0 ≤ a → a < H0 + (Ls.length - m) → c'.data.mem a = c.data.mem a :=
    fun a _ _ => hd.2.2.2.2 a (by omega) (Or.inr (by omega))
  have hc'_H0 : c'.data.mem H0 = Ls.length := by rw [hkeep_low H0 le_rfl (by omega), hmH0]
  have hch' := chainCells_transfer w enc hch (agree_of_mid hmd (by rw [hfp_c]; exact hwin)) hmd.2.1
  obtain ⟨pm, pfp, php, pr2, pr6, pr9, pr10, pr11, pr12, pq⟩ := mapPost_exec dst c'
  rw [hfp_c'] at pm pfp pr2 pr10 pr11 pr12 hres
  rw [ks0, ks1, hslot1, show H0 + (Ls.length - m) - 1 = H0 + (Ls.length - (m + 1)) by omega] at pm
  rw [ks2, hslot2] at pr10
  rw [ks1, hslot1, show H0 + (Ls.length - m) - 1 = H0 + (Ls.length - (m + 1)) by omega] at pr11 pr12
  have hwin_H0 : fp + dst + room ≤ H0 := le_trans hwin hbh
  have hhp_c' : H0 + (Ls.length - m) ≤ c'.data.regs regHp := le_trans hhp_lo hmd.2.1
  have hmidP : Mid dst room 2 c' (execs (mapPost dst) c') :=
    ⟨pfp.trans hfp_c'.symm, by omega, by omega, fun a ha hw => by
      rw [hfp_c'] at hw
      rw [pm, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]⟩
  have hmAll : Mid dst room (mapPreAlloc tf Ls (m + 1)) c₁ (execs (mapPost dst) c') := by
    rw [halloc_s]; exact ((hmid.trans hmd).trans hmidP).mono (by omega)
  have hhp_c'2 : c'.data.regs regHp + 2 ≤ H0 + mapPreAlloc tf Ls (m + 1) := by
    have := hmid.2.2.1; have := hmd.2.2.1; omega
  refine ⟨mapPost_safe dst c' (by simpa using (hkf 0 (by omega)).1) (fits_one hpre)
      (by rw [hfp_c']; exact (hkf 4 (by omega)).2)
      (by rw [hfp_c', ks1, hslot1]; have := hhf H le_rfl; unfold Fits at this ⊢; omega)
      (by have := hhf H le_rfl; unfold Fits at this ⊢; omega),
    ⟨pq.trans (hq.trans hq1), hmAll, by omega, ?_,
     by rw [pm, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), hc'_H0],
     fun j hj => by
       rw [pm, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
         Function.update_of_ne (by omega), Function.update_of_ne (by omega), hkeep_low _ (by omega) (by omega)]
       exact hbuf j (by omega),
     by rw [pfp, pm, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), ks2, hslot2],
     fun hm1 => ⟨by rw [pfp, pm, Function.update_of_ne (by omega), Function.update_self], by
       rw [pfp, pm, Function.update_self, show H0 + (Ls.length - (m + 1)) = H0 + 1 + (Ls.length - 1 - (m + 1)) by omega,
         hkeep_low _ (by omega) (by omega)]; exact hbuf _ (by omega)⟩⟩,
    pr2, pr6, by rw [pr9, pm, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self],
    pr10, pr11, fun hm1 => by rw [pr12, show H0 + (Ls.length - (m + 1)) = H0 by omega, hc'_H0]⟩
  rw [show (execs (mapPost dst) c').data.mem ((execs (mapPost dst) c').data.regs regFp + dst) = c'.data.regs regHp by
      rw [pfp, pm, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self],
    drop_rev_step Ls hmL, List.map_cons]
  rw [List.getElem_reverse] at hres
  exact chainCells_cons w enc hch' hres (agree_of_mid hmidP (by rw [hfp_c']; exact hwin)) (by omega) le_rfl (by omega)
    (by rw [pm, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self])
    (by rw [pm, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self])

theorem map_step' {Γ : List (Ty S)} {ρ : Env Γ} {offs : Slots} {t u : Ty S}
    {hb dst room K H : Nat} {c₁ c c' : RAMCfg numRegs} {L Ls : List t.denote}
    {F : t.denote → u.denote} {tf : t.denote → Nat} {m : Nat} {x : t.denote}
    (hctx : MCtx (w := w) (enc := enc) ρ offs t hb dst room K H c₁ L Ls tf)
    (hst : MapSt (w := w) (enc := enc) t u hb dst room c₁ Ls F tf m c)
    (hm : m < Ls.reverse.length) (hx : x = Ls.reverse[m]) (hq : c'.queries = c.queries)
    (hd : FrameDiscipline w enc u hb (dst + 4) (room - 4) (tf x) c (F x) c') :
    let c'' := execs (mapPost dst) c'
    SafeAll w (mapPost dst) c' ∧ MapSt (w := w) (enc := enc) t u hb dst room c₁ Ls F tf (m + 1) c'' ∧
    c''.data.regs r2 = c₁.data.regs regFp + dst ∧ c''.data.regs r6 = 1 ∧
    c''.data.regs r9 = c''.data.mem (c₁.data.regs regFp + dst) ∧
    c''.data.regs r10 = c₁.data.regs regHp ∧
    c''.data.regs r11 = c₁.data.regs regHp + (Ls.length - (m + 1)) ∧
    (m + 1 = Ls.length → c''.data.regs r12 = Ls.length) := by
  subst hx; exact map_step hctx hst hm hq hd

end MapSteps

/-! ## `mapB` tail, `ExprOK_mapB`, and `GenOK` / `GenW` -/

section MapTail

variable {S : Sig} {O : Ops S} {w : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs}

/-- Time of the `mapB` body before `mapExit`. -/
@[expose] def mapPreT {α : Type} (tf : α → Nat) (Ls : List α) : Nat := (Ls.map (fun x => tf x + 28)).sum + 19

/-- Deterministic model of `[oE, oE + (lf + 47))` (before `mapExit`). -/
@[expose] def mapPreG {α : Type} (K dst oE lf : Nat) (Ls : List α)
    (G : α × Nat → RAMCfg numRegs → RAMCfg numRegs) (c : RAMCfg numRegs) : RAMCfg numRegs :=
  let cE := execs (mapEntry K dst) c
  match Ls.reverse.zipIdx with
  | [] => goto cE (oE + (lf + 47))
  | y :: ys =>
      let cFP := execs mapFillPre (goto cE (oE + 10))
      let cFill := fillG (oE + 16) Ls.length cFP
      let cInit := execs initDW cFill
      dwFn (oE + 25) ((oE + 25) + (lf + 21 + 1)) G y ys cInit

theorem map_tail {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {Γ : List (Ty S)} {t u : Ty S}
    (f : Expr O (t :: Γ) u) (ρ : Env Γ) (offs : Slots) (hb dst room K H : Nat)
    (L Ls : List t.denote) (tf : t.denote → Nat) (oE lf : Nat)
    (gF : t.denote → RAMCfg numRegs → RAMCfg numRegs)
    (hf : ∀ x, BlockSpec (spec := spec) w M p (oE + 25) lf
      (fun c => FramePre w enc (.cons x ρ) ((dst + 3) :: offs) hb (dst + 4) (room - 4) (tf x) c ∧
        exprFitsW w enc f (.cons x ρ))
      (fun c c' => c' = gF x c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc u hb (dst + 4) (room - 4) (tf x) c (f.eval (.cons x ρ)) c')
      (tf x) (fun c => pure (some (gF x c))))
    (hE : BlockAt p oE (mapEntry K dst))
    (hbr0 : p[oE + 9]? = some (.branch (.lt r12 r6) (oE + (lf + 47))))
    (hFP : BlockAt p (oE + 10) mapFillPre) (hFB : BlockAt p (oE + 16) fillBody)
    (hbrF : p[oE + 21]? = some (.branch (.lt regHp r12) (oE + 16)))
    (hInit : BlockAt p (oE + 22) initDW) (hPost : BlockAt p (oE + 25 + lf) (mapPost dst))
    (hbr1 : p[oE + 25 + (lf + 21)]? = some (.branch (.lt r10 r11) (oE + 25)))
    (c₁ : RAMCfg numRegs)
    (hctx : MCtx (w := w) (enc := enc) ρ offs t hb dst room K H c₁ L Ls tf)
    (hval : ∀ x ∈ Ls, ValFitsW w enc t x) (hff : ∀ x ∈ Ls, exprFitsW w enc f (.cons x ρ)) :
    BlockSpec (spec := spec) w M p oE (lf + 47) (fun c => c = c₁)
      (fun c c' => c' = mapPreG K dst oE lf Ls (fun y => execs (mapPost dst) ∘ gF y.1) c ∧
        MapExitPre (w := w) (enc := enc) u hb dst room c₁ (Ls.map (fun x => f.eval (.cons x ρ))) H c')
      (mapPreT tf Ls)
      (fun c => pure (some (mapPreG K dst oE lf Ls (fun y => execs (mapPost dst) ∘ gF y.1) c))) := by
  set F : t.denote → u.denote := fun x => f.eval (.cons x ρ)
  have ⟨hroom, hpre, hrL, hK, hLs, hH⟩ := hctx
  obtain ⟨hkf, hhf, hb0, hwin, hbh⟩ := pre_fits hpre
  have hLlen := hrL.2.2.2.1
  have hlenLs : Ls.length = K - (K - L.length) := by subst hLs; simp only [List.length_take]; omega
  obtain ⟨em, efp, ehp, er2, er6, er8, er9, er12, eqs⟩ := mapEntry_exec K dst c₁
  rw [hLlen, ← hlenLs] at er12
  have hent := (straight_det (spec := spec) (w := w) (M := M) (mapEntry K dst) hE).mono
    (Pre' := fun c => c.pc = oE ∧ c = c₁)
    (fun _ h => ⟨h.1, h.2 ▸ mapEntry_safe K dst c₁ (by simpa using (hkf 0 (by omega)).1) (fits_one hpre) hK (by simpa using (hkf 0 (by omega)).2)⟩)
    (fun _ _ _ h => h) le_rfl
  simp only [mapEntry_length] at hent
  cases hz : Ls.reverse.zipIdx with
  | nil =>
      have hLs0 : Ls = [] := by have := congrArg List.length hz; simp at this; exact this
      have hall := seq_det hent (brSkip_true (.lt r12 r6) (L := lf + 38) (by convert hbr0 using 3; omega) (by omega))
        (fun _ _ hc _ => by subst hc; simp [condHolds, er12, er6, hLs0])
      rw [show 9 + (lf + 38) = lf + 47 by omega] at hall
      refine (hall.congr_f (fun _ _ => by simp only [mapPreG, hz, show oE + 9 + (lf + 38) = oE + (lf + 47) by omega])).mono
        (fun _ h => h) ?_ (by simp [mapPreT])
      rintro _ _ ⟨-, rfl⟩ ⟨hpc, rfl, -, -⟩
      refine ⟨hpc, by simp only [mapPreG, hz, show oE + 9 + (lf + 38) = oE + (lf + 47) by omega], eqs,
        ⟨efp, by simp only [goto_data, ehp]; omega, by simp only [goto_data, ehp]; omega, fun _ _ _ => by simp [goto_data, em]⟩,
        er2, er6, by simp [er12, hLs0], by rw [hLs0]; simp only [List.map_nil, goto_data, er9]; exact chainCells_nil w enc hb _ _ u 0⟩
  | cons y ys =>
      have hn1 : 1 ≤ Ls.length := by have := congrArg List.length hz; simp at this; omega
      have hnL : Ls.length ≤ L.length := by subst hLs; simp
      obtain ⟨_, hy0, -⟩ := drop_zipIdx (k := 0) (by simpa using hz)
      have hEB := seq_det hent (brSkip_false (.lt r12 r6) hbr0 (by omega))
        (fun _ _ hc _ => by subst hc; simp only [condHolds, er12, er6, decide_eq_false_iff_not]; omega)
      rw [show 9 + 1 = 10 by omega] at hEB
      let cB := goto (execs (mapEntry K dst) c₁) (oE + 10); let cFP := execs mapFillPre cB
      have hS_FP := straight_det (spec := spec) (w := w) (M := M) mapFillPre hFP; simp only [mapFillPre_length] at hS_FP
      have hnH : Ls.length ≤ H := by have := mapPreAlloc_add2_le tf Ls 0; simp only [mapPreAlloc] at this; omega
      have hEFP := seq_det hEB hS_FP (fun _ _ hc _ => by
        subst hc; exact mapFillPre_safe cB (by simp only [cB, goto_data, er2, er6, Nat.add_assoc]; exact (hkf 2 (by omega)).2)
          (by simp only [cB, goto_data, ehp, er12]; exact hhf Ls.length hnH))
      rw [show 10 + 6 = 16 by omega] at hEFP
      obtain ⟨fpm, fpfp, fphp, fpr3, fpr5, fpr6, fpr8, fpr12, fpqs⟩ := mapFillPre_exec cB
      simp only [cB, goto_data, em, efp, ehp, er2, er6, er8, er9, er12, Nat.add_assoc] at fpm fpfp fphp fpr3 fpr5 fpr6 fpr8 fpr12
      have hEFill := seq_det hEFP (fill_spec (spec := spec) (M := M) c₁ cFP hFB hbrF hrL hn1 hnL
        fphp fpr6 fpr8 fpr12 (fun a ha1 ha2 => by rw [fpm, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
        (hhf Ls.length hnH)) (fun _ _ hc _ => by subst hc; rfl)
      rw [show 16 + 6 = 22 by omega] at hEFill
      let cFill := fillG (oE + 16) Ls.length cFP
      have hS_Init := straight_det (spec := spec) (w := w) (M := M) initDW hInit; simp only [initDW_length] at hS_Init
      have hSetup := seq_det hEFill hS_Init (fun _ _ hc hpost => by
        subst hc; obtain ⟨-, -, -, -, hr5_f, hr6_f, -, -, -⟩ := hpost.2
        exact initDW_safe cFill (by rw [hr5_f, hr6_f, fpr5, Nat.add_assoc]; exact (hkf 3 (by omega)).2))
      rw [show 22 + 3 = 25 by omega] at hSetup
      have hdw := backDW_spec (H0 := c₁.data.regs regHp) (Ls := Ls) (y := y) (ys := ys)
        (fun y => execs (mapPost dst) ∘ gF y.1) (fun y => tf y.1 + 21)
        (MapSt (w := w) (enc := enc) t u hb dst room c₁ Ls F tf)
        (fun m c => c.data.regs r2 = c₁.data.regs regFp + dst ∧ c.data.regs r6 = 1 ∧
          c.data.regs r9 = c.data.mem (c₁.data.regs regFp + dst) ∧ (m = Ls.length → c.data.regs r12 = Ls.length))
        (MapExitPre (w := w) (enc := enc) u hb dst room c₁ (Ls.map F) H) hbr1 (by omega)
        (fun y ys => by
          have hF_b := (hf y.1).mono (Pre' := fun c => c.pc = oE + 25 ∧ Ls.reverse.zipIdx.drop y.2 = y :: ys ∧ MapSt t u hb dst room c₁ Ls F tf y.2 c)
            (fun _ h => by
              obtain ⟨hm, hy, -⟩ := drop_zipIdx h.2.1; rw [congrArg Prod.fst hy]
              exact ⟨h.1, map_pre hctx hval h.2.2 hm, hff _ (List.mem_reverse.mp (List.getElem_mem hm))⟩)
            (fun _ _ _ h => h) le_rfl
          have hS_P := straight_det (spec := spec) (w := w) (M := M) (mapPost dst) hPost; simp only [mapPost_length] at hS_P
          exact ((seq_det hF_b hS_P (fun _ _ hI hd => by
            obtain ⟨hm, hy, -⟩ := drop_zipIdx hI.1
            exact (map_step' hctx hI.2 hm (congrArg Prod.fst hy) hd.1 hd.2).1)).congr_f (fun _ _ => rfl)).mono
            (fun _ h => h)
            (by rintro _ _ ⟨-, hI⟩ ⟨hpc, rfl, hd, -⟩
                obtain ⟨hm, hy, hdrop⟩ := drop_zipIdx hI.1
                obtain ⟨-, hst', gr2, gr6, gr9, gr10, gr11, gr12⟩ := map_step' hctx hI.2 hm (congrArg Prod.fst hy) hd.1 hd.2
                exact ⟨hpc, rfl, hdrop, hm, hst', ⟨gr2, gr6, gr9, gr12⟩, gr10, gr11⟩) le_rfl)
        (fun _ ⟨hq', hm', _, hch', _, _, _, _⟩ ⟨gr2, gr6, gr9, gr12⟩ => by
          simp only [Nat.sub_self, List.drop_zero] at hch' ⊢
          have := mapPreAlloc_add2_le tf Ls Ls.length
          exact ⟨hq', hm'.mono (by omega), gr2, gr6, by simp [gr12 rfl], by simp only [goto_data, gr9, ← hm'.1]; exact hch'⟩)
        (fun _ _ _ h => h)
      have hall := seq_det hSetup hdw (fun c _ hc hpost => by
        subst hc; obtain ⟨fq, ffp, fhp, fr3, fr5, fr6, fr7, fle, fj⟩ := hpost.1.2
        obtain ⟨im, ifp, ihp, iqs⟩ := initDW_exec cFill
        rw [fr3, fr5, fr6, fr7, fhp, fpr3, fpr5, show c.data.regs regFp + (dst + (1 + 1)) + 1 = c.data.regs regFp + (dst + 3) by omega] at im
        show Ls.reverse.zipIdx.drop y.2 = y :: ys ∧ MapSt _ _ _ _ _ _ _ _ _ y.2 _
        rw [congrArg Prod.snd hy0]
        refine ⟨by simpa using hz, iqs.trans (fq.trans (fpqs.trans eqs)),
          ⟨ifp.trans (ffp.trans fpfp), by rw [ihp, fhp]; omega, by rw [ihp, fhp]; simp [mapPreAlloc], fun a ha hw => by
            rw [im, Function.update_of_ne (by omega), Function.update_of_ne (by omega), fle a (by omega), fpm,
              Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]⟩,
          by rw [ihp, fhp]; omega,
          by simp only [Nat.sub_zero, List.drop_length, List.map_nil]; exact chainCells_nil w enc hb _ _ u _,
          by rw [im, Function.update_of_ne (by omega), Function.update_of_ne (by omega), fle _ le_rfl, fpm,
               Function.update_of_ne (by omega), Function.update_self],
          fun j hj => by rw [im, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact fj j (by omega),
          by rw [ifp.trans (ffp.trans fpfp), im, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
               fle _ (by omega), fpm, Function.update_self],
          fun _ => by rw [ifp.trans (ffp.trans fpfp)]; exact ⟨by rw [im, Function.update_of_ne (by omega), Function.update_self]; omega, by rw [im, Function.update_self]; rfl⟩⟩)
      rw [show 25 + (lf + 21 + 1) = lf + 47 by omega] at hall
      refine (hall.congr_f (fun _ _ => by simp only [mapPreG, hz])).mono (fun _ h => h)
        (by rintro _ _ ⟨-, rfl⟩ ⟨hpc, rfl, -, hF⟩; exact ⟨hpc, by simp only [mapPreG, hz], hF⟩) ?_
      rw [dwTime_eq]
      have h1 : ((y :: ys).map (fun y => tf y.1 + 21)).sum = (Ls.map (fun x => tf x + 21)).sum := by
        rw [← hz, show (fun y : t.denote × Nat => tf y.1 + 21) = (fun x => tf x + 21) ∘ Prod.fst from rfl,
          ← List.map_map, List.zipIdx_map_fst, List.map_reverse, List.sum_reverse]
      have h2 : ys.length + 1 = Ls.length := by have := congrArg List.length hz; simp at this; omega
      rw [h1, mapPreT, sum_map_add_const, sum_map_add_const]; omega

/-- **`mapB` expression contract.** Time `tl ρ + Σ_{x ∈ take K l} (tf x + 28) + 24`. -/
theorem ExprOK_mapB {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Expr O (t :: Γ) u) (offs : Slots) (dst room o ll lf : Nat)
    (tl : Env Γ → Nat) (tf : Env (t :: Γ) → Nat) (hroom : 5 ≤ room)
    (hl : ExprOK w M enc p o ll l offs dst room tl)
    (hf : ExprOK w M enc p (o + ll + 25) lf f ((dst + 3) :: offs) (dst + 4) (room - 4) tf)
    (hE : BlockAt p (o + ll) (mapEntry K dst))
    (hbr0 : p[o + ll + 9]? = some (.branch (.lt r12 r6) (o + ll + lf + 47)))
    (hFP : BlockAt p (o + ll + 10) mapFillPre) (hFB : BlockAt p (o + ll + 16) fillBody)
    (hbrF : p[o + ll + 21]? = some (.branch (.lt regHp r12) (o + ll + 16)))
    (hInit : BlockAt p (o + ll + 22) initDW) (hPost : BlockAt p (o + ll + 25 + lf) (mapPost dst))
    (hbr1 : p[o + ll + lf + 46]? = some (.branch (.lt r10 r11) (o + ll + 25)))
    (hExit : BlockAt p (o + ll + lf + 47) mapExit) :
    ExprOK w M enc p o (ll + lf + 52) (.mapB K l f) offs dst room
      (fun ρ => tl ρ + mapT (fun x => tf (.cons x ρ)) ((l.eval ρ).take K)) := by
  intro ρ hb ι spec _ _
  set L := l.eval ρ; set Ls := L.take K
  set tf' : t.denote → Nat := fun x => tf (.cons x ρ)
  set F : t.denote → u.denote := fun x => f.eval (.cons x ρ)
  set T := tl ρ + mapT tf' Ls
  obtain ⟨gL, hgL⟩ := hl ρ hb (spec := spec)
  choose gF hgF using fun x : t.denote => hf (.cons x ρ) hb (spec := spec)
  have hL' := hgL.mono (Pre' := fun c => c.pc = o ∧ (FramePre w enc ρ offs hb dst room T c ∧ exprFitsW w enc (.mapB K l f) ρ))
    (fun _ h => ⟨h.1, FramePre.mono_head h.2.1 (by omega), h.2.2.2.1⟩) (fun _ _ _ h => h) le_rfl
  let gT := mapPreG K dst (o + ll) lf Ls (fun y => execs (mapPost dst) ∘ gF y.1)
  have hTail : BlockSpec (spec := spec) w M p (o + ll) (lf + 47)
      (fun c₁ => MCtx (w := w) (enc := enc) ρ offs t hb dst room K (mapT tf' Ls) c₁ L Ls tf' ∧
        (∀ x ∈ Ls, ValFitsW w enc t x) ∧ (∀ x ∈ Ls, exprFitsW w enc f (.cons x ρ)))
      (fun c₁ c' => c' = gT c₁ ∧ MapExitPre (w := w) (enc := enc) u hb dst room c₁ (Ls.map F) (mapT tf' Ls) c')
      (mapPreT tf' Ls) (fun c₁ => pure (some (gT c₁))) :=
    blockSpec_pointwise (fun c₁ _ hpre =>
      (map_tail f ρ offs hb dst room K (mapT tf' Ls) L Ls tf' (o + ll) lf gF hgF
        hE (by rw [Nat.add_assoc (o + ll) lf 47] at hbr0; exact hbr0) hFP hFB hbrF hInit hPost
        (by convert hbr1 using 2; omega)
        c₁ hpre.1 hpre.2.1 hpre.2.2).mono (fun _ h => h)
        (by rintro _ _ ⟨-, rfl⟩ ⟨hpc, h1, h2⟩; exact ⟨hpc, h1, h2⟩) le_rfl)
  have hPreEx := seq_det hL' hTail (fun c _ ⟨hF0, hK, hfl, hff⟩ hqL => by
    have hF1 : FramePre w enc ρ offs hb dst room (mapT tf' Ls) (gL c) :=
      FramePre.mono_head (pre_of_mid hF0 (Mid.ofDisc hqL.2) (by omega) le_rfl le_rfl) (by omega)
    exact ⟨⟨hroom, hF1, disc_repr hqL.2, hK, rfl, le_rfl⟩,
      fun x hx => (exprFitsW_val w enc l ρ hF0.2.2.2.2.2.2 hfl).2 x (List.mem_of_mem_take hx), hff⟩)
  rw [show ll + (lf + 47) = ll + lf + 47 by omega] at hPreEx
  have hS_Ex := straight_det (spec := spec) (w := w) (M := M) mapExit
    (blockAt_cast _ hExit (by omega) : BlockAt p (o + (ll + lf + 47)) mapExit)
  simp only [mapExit_length] at hS_Ex
  have hall := seq_det hPreEx hS_Ex (fun c _ hP ⟨⟨_, hdL⟩, ⟨_, hmT, _, er6, _, _⟩⟩ => by
    refine mapExit_safe _ ?_; rw [er6, Nat.add_assoc]
    have := (Mid.ofDisc hdL).2.2.1; have := hmT.2.2.1; have : 2 ≤ mapT tf' Ls := by simp [mapT]
    have := (pre_fits hP.1).2.1 T le_rfl; unfold Fits at this ⊢; omega)
  rw [show ll + lf + 47 + 5 = ll + lf + 52 by omega] at hall
  refine ⟨fun c => execs mapExit (gT (gL c)), hall.mono (fun _ h => h) ?_ (by dsimp only [T, Ls, L, tf', mapT, mapPreT]; omega)⟩
  rintro c _ ⟨-, hF0, hfit⟩ ⟨hpc, rfl, ⟨⟨hqL, hdL⟩, ⟨hqT, hmT, er2, er6, er12, hch⟩⟩, -⟩
  set cM := gT (gL c)
  obtain ⟨xm, xfp, xhp, xqs⟩ := mapExit_exec cM
  rw [er2, er6, er12, hdL.1] at xm; rw [er6, Nat.add_assoc] at xhp
  have hmL : Mid dst room (tl ρ) c (gL c) := Mid.ofDisc hdL
  have hbh_cM : hb ≤ cM.data.regs regHp := by have := hF0.2.2.2.2.1; have := hmL.2.1; have := hmT.2.1; omega
  have hwin_c : c.data.regs regFp + dst + room ≤ hb := hF0.2.2.2.1
  have hmEx : Mid dst room 2 cM (execs mapExit cM) := ⟨xfp, by omega, by omega, fun _ _ hw => by
    rw [hmT.1, hdL.1] at hw; rw [xm, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]⟩
  have hmAll : Mid dst room T c (execs mapExit cM) := by
    have : 2 ≤ mapT tf' Ls := by simp [mapT]
    exact ((hmL.trans hmT).trans hmEx).mono (by omega)
  refine ⟨hpc, rfl, xqs.trans (hqT.trans hqL), hmAll.discipline le_rfl ?_⟩
  rw [show (execs mapExit cM).data.mem (c.data.regs regFp + dst) = cM.data.regs regHp by rw [xm, Function.update_self]]
  exact repr_of_chainCells w enc hch
    (fun _ _ _ => by rw [xm, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    hF0.2.2.1 hbh_cM le_rfl (by omega)
    (by have hK := hfit.1; have := List.length_take_le K (l.eval ρ); simp only [Expr.eval, List.length_map, Fits] at hK ⊢; omega)
    (by rw [xm, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]; simp [Expr.eval, Ls, L])
    (by rw [xm, Function.update_of_ne (by omega), Function.update_self])

end MapTail

section MapGen

variable {S : Sig} {O : Ops S} {w : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {B : Nat}

/-- Code generator for `Expr.mapB K l f` (`ExtCode.mapB`). -/
@[expose] def codeMapB (K : Nat) (gl : Gen) (ll : Nat) (gf : Gen) (lf : Nat) : Gen := fun offs dst o =>
  gl offs dst o ++ mapEntry K dst ++ [.branch (.lt r12 r6) (o + ll + lf + 47)] ++
    mapFillPre ++ fillBody ++ [.branch (.lt regHp r12) (o + ll + 16)] ++ initDW ++
    gf ((dst + 3) :: offs) (dst + 4) (o + ll + 25) ++
    mapPost dst ++ [.branch (.lt r10 r11) (o + ll + 25)] ++ mapExit

/-- Length of `codeMapB` (`ExtCode.mapBLen`). -/
@[expose] def mapBLen (_ ll lf : Nat) : Nat := ll + lf + 52

/-- Window requirement of `codeMapB` (`ExtCode.mapBReq`). -/
@[expose] def mapBReq (_ rl rf : Nat) : Nat := max 5 (max rl (rf + 4))

theorem mapBLen_le (K ll lf : Nat) : mapBLen K ll lf ≤ ll + lf + 52 := le_rfl

theorem codeMapB_length (K : Nat) {gl gf : Gen} {ll lf : Nat}
    (hlL : ∀ offs dst o, (gl offs dst o).length = ll) (hlF : ∀ offs dst o, (gf offs dst o).length = lf)
    (offs : Slots) (dst o : Nat) : (codeMapB K gl ll gf lf offs dst o).length = ll + lf + 52 := by
  simp only [codeMapB, List.length_append, List.length_cons, List.length_nil, hlL, hlF,
    mapEntry_length, mapFillPre_length, fillBody_length, initDW_length, mapPost_length, mapExit_length]; omega

theorem codeMapB_pieces {p : RAMProgram numRegs} {K ll lf dst o : Nat} {gl gf : Gen}
    {offs : Slots} (hlL : ∀ offs dst o, (gl offs dst o).length = ll)
    (hlF : ∀ offs dst o, (gf offs dst o).length = lf)
    (hblk : BlockAt p o (codeMapB K gl ll gf lf offs dst o)) :
    BlockAt p o (gl offs dst o) ∧ BlockAt p (o + ll) (mapEntry K dst) ∧
    p[o + ll + 9]? = some (.branch (.lt r12 r6) (o + ll + lf + 47)) ∧
    BlockAt p (o + ll + 10) mapFillPre ∧ BlockAt p (o + ll + 16) fillBody ∧
    p[o + ll + 21]? = some (.branch (.lt regHp r12) (o + ll + 16)) ∧
    BlockAt p (o + ll + 22) initDW ∧
    BlockAt p (o + ll + 25) (gf ((dst + 3) :: offs) (dst + 4) (o + ll + 25)) ∧
    BlockAt p (o + ll + 25 + lf) (mapPost dst) ∧
    p[o + ll + lf + 46]? = some (.branch (.lt r10 r11) (o + ll + 25)) ∧
    BlockAt p (o + ll + lf + 47) mapExit := by
  simp only [codeMapB] at hblk
  have b10 := hblk.left; have b9 := b10.left; have b8 := b9.left; have b7 := b8.left
  have b6 := b7.left; have b5 := b6.left; have b4 := b5.left; have b3 := b4.left; have b2 := b3.left
  refine ⟨b2.left, blockAt_cast _ b2.right ?_, BlockAt.singleton (blockAt_cast _ b3.right ?_),
    blockAt_cast _ b4.right ?_, blockAt_cast _ b5.right ?_, BlockAt.singleton (blockAt_cast _ b6.right ?_),
    blockAt_cast _ b7.right ?_, blockAt_cast _ b8.right ?_, blockAt_cast _ b9.right ?_,
    BlockAt.singleton (blockAt_cast _ b10.right ?_), blockAt_cast _ hblk.right ?_⟩ <;>
    (simp only [List.length_append, List.length_cons, List.length_nil, hlL, hlF,
      mapEntry_length, mapFillPre_length, fillBody_length, initDW_length, mapPost_length]; try omega)

/-- **`mapB` generator** (parametric in `B`, valid for any `28 ≤ B`, e.g. `B = 28` or `B = 35`). -/
theorem gen_mapB {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Expr O (t :: Γ) u) {gl gf : Gen} {ll rl lf rf : Nat}
    {Xl : Env Γ → Nat} {Xf : Env (t :: Γ) → Nat}
    (hl : GenOK w M enc B gl ll rl Xl l) (hf : GenOK w M enc B gf lf rf Xf f) (hB28 : 28 ≤ B) :
    GenOK w M enc B (codeMapB K gl ll gf lf) (mapBLen K ll lf) (mapBReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (Expr.mapB K l f) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hl; obtain ⟨hlF, tF, hbF, okF⟩ := hf
  refine ⟨codeMapB_length K hlL hlF, fun ρ => tL ρ + mapT (fun x => tF (.cons x ρ)) ((l.eval ρ).take K), fun ρ => ?_,
    fun p offs dst room o hr hblk => by
      simp only [mapBReq] at hr; obtain ⟨hL, hE, hbr0, hFP, hFB, hbrF, hInit, hF, hPost, hbr1, hExit⟩ := codeMapB_pieces hlL hlF hblk
      exact ExprOK_mapB K l f offs dst room o ll lf tL tF (by omega)
        (okL p offs dst room o (by omega) hL) (okF p ((dst + 3) :: offs) (dst + 4) (room - 4) (o + ll + 25) (by omega) hF)
        hE hbr0 hFP hFB hbrF hInit hPost hbr1 hExit⟩
  simp only [mapT, Expr.cost, loopX]
  have hsum := sum_map_le_linear ((l.eval ρ).take K) (f := fun x => tF (.cons x ρ) + 28)
    (g := fun x => Xf (.cons x ρ)) (c := B * f.cost + 28) (fun x _ => by have := hbF (.cons x ρ); omega)
  have hprod := gen_cost_aux (fc := f.cost) hB28 (List.length_take_le K (l.eval ρ))
  have hmul : B * (l.cost + K * (f.cost + 1) + 1) = B * l.cost + B * (K * (f.cost + 1)) + B := by simp only [Nat.mul_add, Nat.mul_one]
  have := hbL ρ; omega

/-- Specialization of `gen_mapB` to `B = 28` matching `ExtOK.mapB_ok`. -/
theorem mapB_ok {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Expr O (t :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gf : Gen)
    (lf rf : Nat) (Xf : Env (t :: Γ) → Nat)
    (hl : GenOK w M enc 28 gl ll rl Xl l) (hf : GenOK w M enc 28 gf lf rf Xf f) :
    GenOK w M enc 28 (codeMapB K gl ll gf lf) (mapBLen K ll lf) (mapBReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (Expr.mapB K l f) :=
  gen_mapB K l f hl hf (by omega)

/-- Specialization of `gen_mapB` to `B = 35` matching `ExtOK.mapB_ok` at `B = 35`. -/
theorem mapB_ok35 {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Expr O (t :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gf : Gen)
    (lf rf : Nat) (Xf : Env (t :: Γ) → Nat)
    (hl : GenOK w M enc 35 gl ll rl Xl l) (hf : GenOK w M enc 35 gf lf rf Xf f) :
    GenOK w M enc 35 (codeMapB K gl ll gf lf) (mapBLen K ll lf) (mapBReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (Expr.mapB K l f) :=
  gen_mapB K l f hl hf (by omega)

theorem wideSum_mapEntry {N K dst : Nat} (hN : 15 ≤ N) (hd : dst ≤ N) :
    wideSum N (mapEntry K dst) ≤ 2 * bits K + 2 := by
  change wideSum N ([.const r2 dst, .bin .add r2 regFp r2, .const r6 1, .load r8 r2, .load r5 r8] ++
    [RAMInstr.const r9 K, .bin .sub r12 r9 r5] ++ [.bin .sub r12 r9 r12, .const r9 0]) ≤ _
  exact wideSum_lit hN r9 K (by sp_tac) trivial (by sp_tac)

/-- **`mapB` code-size bound** (`ExtW.mapB`). -/
theorem genW_mapB {N : Nat} (hN : 15 ≤ N) (K : Nat) (gl : Gen) (ll rl Ll : Nat)
    (gf : Gen) (lf rf Lf : Nat) (hL : GenW N gl ll rl Ll) (hF : GenW N gf lf rf Lf) :
    GenW N (codeMapB K gl ll gf lf) (mapBLen K ll lf) (mapBReq K rl rf) (2 * bits K + 2 + Ll + Lf) := by
  intro offs dst o ho hd hl; simp only [mapBLen, mapBReq] at hd hl ⊢
  obtain ⟨h1, h2⟩ := hL offs dst o ho (by omega) (by omega)
  obtain ⟨h3, h4⟩ := hF ((dst + 3) :: offs) (dst + 4) (o + ll + 25) (offs_cons (by omega) ho) (by omega) (by omega)
  have eE := wideSum_mapEntry (K := K) hN (dst := dst) (by omega)
  have eB0 := wideSum_branch hN (.lt r12 r6) (t := o + ll + lf + 47) (by omega)
  have eBF := wideSum_branch hN (.lt regHp r12) (t := o + ll + 16) (by omega)
  have eB1 := wideSum_branch hN (.lt r10 r11) (t := o + ll + 25) (by omega)
  have eFP : wideSum N mapFillPre = 0 := wideSum_of_smallP hN (by simp only [mapFillPre]; sp_tac)
  have eFB : wideSum N fillBody = 0 := wideSum_of_smallP hN (by simp only [fillBody]; sp_tac)
  have eIn : wideSum N initDW = 0 := wideSum_of_smallP hN (by simp only [initDW]; sp_tac)
  have ePo : wideSum N (mapPost dst) = 0 := wideSum_of_smallP hN (by simp only [mapPost]; sp_tac)
  have eEx : wideSum N mapExit = 0 := wideSum_of_smallP hN (by simp only [mapExit]; sp_tac)
  simp only [codeMapB, List.length_append, List.length_cons, List.length_nil, wideSum_append, h1, h3,
    mapEntry_length, mapFillPre_length, fillBody_length, initDW_length, mapPost_length, mapExit_length,
    eB0, eFP, eFB, eBF, eIn, ePo, eB1, eEx]
  exact ⟨by omega, by omega⟩

end MapGen

/-! ## `foldrB` loop state and step lemmas -/

section FoldrSteps

variable {S : Sig} {O : Ops S} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

/-- Suffix accumulator after `m` backwards steps of `foldrB`. -/
@[expose] def foldrAcc {α β : Type} (step : α → β → β) (Ls : List α) (z0 : β) (m : Nat) : β :=
  (Ls.drop (Ls.length - m)).foldr step z0

/-- Time of the `foldrB` tail after `z` (slot `dst`) and `l` (slot `dst + 1`) evaluate. -/
@[expose] def foldrT {α β : Type} (step : α → β → β) (tf : α → β → Nat) (Ls : List α) (z0 : β) : Nat :=
  foldrX step (fun x acc => tf x acc + 22) Ls z0 + 16

/-- Heap words allocated relative to `c₁` before backwards iteration `m` of `foldrB`. -/
@[expose] def foldrPreAlloc {α β : Type} (step : α → β → β) (tf : α → β → Nat) (Ls : List α) (z0 : β) (m : Nat) : Nat :=
  Ls.length + ((Ls.reverse.zipIdx.take m).map (fun y => tf y.1 (foldrAcc step Ls z0 y.2))).sum

theorem foldrPreAlloc_succ {α β : Type} (step : α → β → β) (tf : α → β → Nat) (Ls : List α)
    (z0 : β) {m : Nat} (hm : m < Ls.reverse.length) :
    foldrPreAlloc step tf Ls z0 (m + 1) = foldrPreAlloc step tf Ls z0 m + tf Ls.reverse[m] (foldrAcc step Ls z0 m) := by
  have hm' : m < Ls.reverse.zipIdx.length := by simpa using hm
  simp only [foldrPreAlloc, List.take_add_one, List.getElem?_eq_getElem hm', List.getElem_zipIdx,
    Nat.zero_add, Option.toList, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

theorem foldrPreAlloc_le {α β : Type} (step : α → β → β) (tf : α → β → Nat) (Ls : List α) (z0 : β) (m : Nat) :
    foldrPreAlloc step tf Ls z0 m ≤ foldrT step tf Ls z0 := by
  have h1 := sum_map_take_le (fun y : α × Nat => tf y.1 (foldrAcc step Ls z0 y.2)) Ls.reverse.zipIdx m
  have h2 := rev_zipIdx_sum_foldrX step tf Ls z0; have h3 := foldrX_add_const step tf 22 Ls z0
  simp only [foldrPreAlloc, foldrT, foldrAcc] at h1 h2 h3 ⊢; omega

theorem valFitsW_foldr_drop {Γ : List (Ty S)} {t u : Ty S} (f : Expr O (t :: u :: Γ) u)
    (ρ : Env Γ) (Ls : List t.denote) (z0 : u.denote)
    (hρ : EnvFitsW w enc ρ) (hvL : ∀ x ∈ Ls, ValFitsW w enc t x) (hvZ : ValFitsW w enc u z0)
    (hff : ∀ (j : Nat) (x : t.denote), Ls[j]? = some x →
      exprFitsW w enc f (.cons x (.cons ((Ls.drop (j + 1)).foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) z0) ρ)))
    (k : Nat) :
    ValFitsW w enc u ((Ls.drop k).foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) z0) :=
  foldr_prop (ValFitsW w enc u) (fun y acc => f.eval (.cons y (.cons acc ρ))) z0 hvZ (Ls.drop k)
    (fun i x hxi hacc => by
      rw [List.getElem?_drop] at hxi; rw [List.drop_drop, ← Nat.add_assoc] at hacc ⊢
      exact exprFitsW_val w enc f _ ⟨hvL x (List.mem_of_getElem? hxi), hacc, hρ⟩ (hff (k + i) x hxi))

/-- Fixed context at `c₁` (right after `z` into `dst` and `l` into `dst + 1`) for `foldrB`. -/
@[expose] def FCtx {Γ : List (Ty S)} (ρ : Env Γ) (offs : Slots) (t u : Ty S) (hb dst room K H : Nat)
    (c₁ : RAMCfg numRegs) (L Ls : List t.denote) (z0 : u.denote)
    (step : t.denote → u.denote → u.denote) (tf : t.denote → u.denote → Nat) : Prop :=
  5 ≤ room ∧ FramePre w enc ρ offs hb dst room H c₁ ∧
  Repr w enc hb (c₁.data.regs regHp) c₁.data.mem u z0 (c₁.data.mem (c₁.data.regs regFp + dst)) ∧
  Repr w enc hb (c₁.data.regs regHp) c₁.data.mem (.list t) L (c₁.data.mem (c₁.data.regs regFp + (dst + 1))) ∧
  Fits w K ∧ Ls = L.take K ∧ foldrT step tf Ls z0 ≤ H

/-- Backwards loop state of `foldrB` after `m` items (`0 ≤ m ≤ Ls.length`, `1 ≤ Ls.length`). -/
@[expose] def FoldrSt (t u : Ty S) (hb dst room : Nat) (c₁ : RAMCfg numRegs) (Ls : List t.denote)
    (z0 : u.denote) (step : t.denote → u.denote → u.denote) (tf : t.denote → u.denote → Nat)
    (m : Nat) (c : RAMCfg numRegs) : Prop :=
  let H0 := c₁.data.regs regHp
  let hdr := c₁.data.mem (c₁.data.regs regFp + (dst + 1))
  c.queries = c₁.queries ∧ Mid dst room (foldrPreAlloc step tf Ls z0 m) c₁ c ∧
  H0 + (Ls.length - m) ≤ c.data.regs regHp ∧
  Repr w enc hb (c.data.regs regHp) c.data.mem u (foldrAcc step Ls z0 m) (c.data.mem (c.data.regs regFp + dst)) ∧
  (∀ j, j + 1 < Ls.length - m → c.data.mem (H0 + 1 + j) = cellWord c₁.data.mem hdr j) ∧
  c.data.mem (c.data.regs regFp + (dst + 2)) = H0 ∧
  (m < Ls.length →
    c.data.mem (c.data.regs regFp + (dst + 1)) = H0 + (Ls.length - m) ∧
    c.data.mem (c.data.regs regFp + (dst + 3)) = cellWord c₁.data.mem hdr (Ls.length - 1 - m))

/-- Precondition + `exprFitsW` of `f` at backwards step `m` (`y = (Ls.reverse[m], m)`). -/
theorem foldr_pre {Γ : List (Ty S)} {t u : Ty S} (f : Expr O (t :: u :: Γ) u) {ρ : Env Γ}
    {offs : Slots} {hb dst room K H : Nat} {c₁ c : RAMCfg numRegs} {L Ls : List t.denote}
    {z0 : u.denote} {tf : t.denote → u.denote → Nat} {m : Nat}
    (hctx : FCtx (w := w) (enc := enc) ρ offs t u hb dst room K H c₁ L Ls z0 (fun x acc => f.eval (.cons x (.cons acc ρ))) tf)
    (hvL : ∀ x ∈ Ls, ValFitsW w enc t x) (hvZ : ValFitsW w enc u z0)
    (hff : ∀ (j : Nat) (x : t.denote), Ls[j]? = some x →
      exprFitsW w enc f (.cons x (.cons ((Ls.drop (j + 1)).foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) z0) ρ)))
    (hst : FoldrSt (w := w) (enc := enc) t u hb dst room c₁ Ls z0 (fun x acc => f.eval (.cons x (.cons acc ρ))) tf m c)
    (hm : m < Ls.reverse.length) :
    let step := fun x acc => f.eval (.cons x (.cons acc ρ))
    let acc := foldrAcc step Ls z0 m
    FramePre w enc (.cons Ls.reverse[m] (.cons acc ρ)) ((dst + 3) :: dst :: offs) hb (dst + 4) (room - 4) (tf Ls.reverse[m] acc) c ∧
    exprFitsW w enc f (.cons Ls.reverse[m] (.cons acc ρ)) := by
  set step := fun x acc => f.eval (.cons x (.cons acc ρ))
  obtain ⟨hroom, hpre, -, hrL, -, hLs, hH⟩ := hctx; obtain ⟨-, hmid, -, hrAcc, -, -, hslots⟩ := hst
  have hmL : m < Ls.length := by simpa using hm
  have halloc : foldrPreAlloc step tf Ls z0 m + tf Ls.reverse[m] (foldrAcc step Ls z0 m) ≤ H := by
    rw [← foldrPreAlloc_succ step tf Ls z0 hm]; exact le_trans (foldrPreAlloc_le step tf Ls z0 (m + 1)) hH
  obtain ⟨hf, ho, hb0, hwin', hbh, hfit, henv⟩ := pre_of_mid (dst' := dst + 4) (room' := room - 4) hpre hmid (by omega) (by omega) (by omega)
  let j := Ls.length - 1 - m; have hjLs : j < Ls.length := by omega
  refine ⟨⟨⟨rev_elem_repr hrL hLs hmid hpre.2.2.2.1 hm (hslots hmL).2, hrAcc, hf⟩,
    fun o' ho' => by rcases List.mem_cons.mp ho' with rfl | ho' <;> [omega; (rcases List.mem_cons.mp ho' with rfl | ho' <;> [omega; (have := ho o' ho'; omega)])],
    hb0, hwin', hbh, by unfold Fits at hfit ⊢; omega,
    ⟨hvL _ (List.mem_reverse.mp (List.getElem_mem hm)), valFitsW_foldr_drop f ρ Ls z0 henv hvL hvZ hff (Ls.length - m), henv⟩⟩, ?_⟩
  have hffj := hff j Ls[j] (List.getElem?_eq_getElem hjLs)
  rw [show j + 1 = Ls.length - m by omega] at hffj; rwa [List.getElem_reverse]

/-- One backwards step of `foldrB`: `f` into `dst + 4` followed by `foldrPost dst`. -/
theorem foldr_step {Γ : List (Ty S)} {ρ : Env Γ} {offs : Slots} {t u : Ty S}
    {hb dst room K H : Nat} {c₁ c c' : RAMCfg numRegs} {L Ls : List t.denote}
    {z0 : u.denote} {step : t.denote → u.denote → u.denote} {tf : t.denote → u.denote → Nat} {m : Nat}
    (hctx : FCtx (w := w) (enc := enc) ρ offs t u hb dst room K H c₁ L Ls z0 step tf)
    (hst : FoldrSt (w := w) (enc := enc) t u hb dst room c₁ Ls z0 step tf m c)
    (hm : m < Ls.reverse.length) (hq : c'.queries = c.queries)
    (hd : FrameDiscipline w enc u hb (dst + 4) (room - 4) (tf Ls.reverse[m] (foldrAcc step Ls z0 m)) c
      (step Ls.reverse[m] (foldrAcc step Ls z0 m)) c') :
    let c'' := execs (foldrPost dst) c'
    SafeAll w (foldrPost dst) c' ∧
    FoldrSt (w := w) (enc := enc) t u hb dst room c₁ Ls z0 step tf (m + 1) c'' ∧
    c''.data.regs r10 = c₁.data.regs regHp ∧
    c''.data.regs r11 = c₁.data.regs regHp + (Ls.length - (m + 1)) := by
  obtain ⟨hroom, hpre, -, -, -, -, hH⟩ := hctx; obtain ⟨hq1, hmid, hhp_lo, -, hbuf, hslot2, hslots⟩ := hst
  have hmL : m < Ls.length := by simpa using hm
  obtain ⟨hslot1, hslot3⟩ := hslots hmL; obtain ⟨hkf, hhf, hb0, hwin, hbh⟩ := pre_fits hpre
  set H0 := c₁.data.regs regHp; set fp := c₁.data.regs regFp
  have hnH : Ls.length ≤ H := by have := foldrPreAlloc_le step tf Ls z0 0; simp only [foldrPreAlloc] at this; omega
  have hmd := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega)
  have hres := disc_repr hd
  have hfp_c : c.data.regs regFp = fp := hmid.1; have hfp_c' : c'.data.regs regFp = fp := hmd.1.trans hfp_c
  rw [hfp_c] at hslot2 hslot1 hslot3
  have hkeep_slot : ∀ i, i < 4 → c'.data.mem (fp + (dst + i)) = c.data.mem (fp + (dst + i)) :=
    fun i hi => by rw [← hfp_c]; exact hd.2.2.2.2 _ (by omega) (Or.inl (by omega))
  have ks1 := hkeep_slot 1 (by omega); have ks2 := hkeep_slot 2 (by omega)
  have hkeep_low : ∀ a, H0 ≤ a → a < H0 + (Ls.length - m) → c'.data.mem a = c.data.mem a :=
    fun a _ _ => hd.2.2.2.2 a (by omega) (Or.inr (by omega))
  obtain ⟨pm, pfp, php, pr10, pr11, pq⟩ := foldrPost_exec dst c'
  rw [hfp_c'] at pm pfp pr10 pr11 hres; rw [ks2, hslot2] at pr10
  rw [ks1, hslot1, show H0 + (Ls.length - m) - 1 = H0 + (Ls.length - (m + 1)) by omega] at pm pr11
  have hwin_H0 : fp + dst + room ≤ H0 := le_trans hwin hbh
  have hmidP : Mid dst room 0 c' (execs (foldrPost dst) c') := ⟨pfp.trans hfp_c'.symm, by omega, by omega, fun a ha hw => by
    rw [hfp_c'] at hw; rw [pm, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]⟩
  have hmAll : Mid dst room (foldrPreAlloc step tf Ls z0 (m + 1)) c₁ (execs (foldrPost dst) c') := by
    rw [foldrPreAlloc_succ step tf Ls z0 hm]; exact ((hmid.trans hmd).trans hmidP).mono (by omega)
  refine ⟨foldrPost_safe dst c' (by simpa using (hkf 0 (by omega)).1) (fits_one hpre)
      (by rw [hfp_c']; exact (hkf 4 (by omega)).2)
      (by rw [hfp_c', ks1, hslot1]; have := hhf H le_rfl; unfold Fits at this ⊢; omega),
    ⟨pq.trans (hq.trans hq1), hmAll, by have := hmd.2.1; omega, ?_,
     fun j hj => by rw [pm, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hkeep_low _ (by omega) (by omega)]; exact hbuf j (by omega),
     by rw [pfp, pm, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), ks2, hslot2],
     fun hm1 => ⟨by rw [pfp, pm, Function.update_of_ne (by omega), Function.update_self], by
       rw [pfp, pm, Function.update_self, show H0 + (Ls.length - (m + 1)) = H0 + 1 + (Ls.length - 1 - (m + 1)) by omega,
         hkeep_low _ (by omega) (by omega)]; exact hbuf _ (by omega)⟩⟩, pr10, pr11⟩
  rw [show (execs (foldrPost dst) c').data.mem ((execs (foldrPost dst) c').data.regs regFp + dst) = c'.data.mem (fp + (dst + 4)) by
      rw [pfp, pm, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self],
    php, show foldrAcc step Ls z0 (m + 1) = step Ls.reverse[m] (foldrAcc step Ls z0 m) by
      simp only [foldrAcc, drop_rev_step Ls hmL, List.foldr_cons, List.getElem_reverse]]
  exact Repr_transfer w enc (agree_of_mid hmidP (by rw [hfp_c']; exact hwin)) le_rfl u _ _ hres

theorem foldr_step' {Γ : List (Ty S)} {ρ : Env Γ} {offs : Slots} {t u : Ty S}
    {hb dst room K H : Nat} {c₁ c c' : RAMCfg numRegs} {L Ls : List t.denote}
    {z0 : u.denote} {step : t.denote → u.denote → u.denote} {tf : t.denote → u.denote → Nat} {m : Nat} {x : t.denote}
    (hctx : FCtx (w := w) (enc := enc) ρ offs t u hb dst room K H c₁ L Ls z0 step tf)
    (hst : FoldrSt (w := w) (enc := enc) t u hb dst room c₁ Ls z0 step tf m c)
    (hm : m < Ls.reverse.length) (hx : x = Ls.reverse[m]) (hq : c'.queries = c.queries)
    (hd : FrameDiscipline w enc u hb (dst + 4) (room - 4) (tf x (foldrAcc step Ls z0 m)) c (step x (foldrAcc step Ls z0 m)) c') :
    let c'' := execs (foldrPost dst) c'
    SafeAll w (foldrPost dst) c' ∧ FoldrSt (w := w) (enc := enc) t u hb dst room c₁ Ls z0 step tf (m + 1) c'' ∧
    c''.data.regs r10 = c₁.data.regs regHp ∧ c''.data.regs r11 = c₁.data.regs regHp + (Ls.length - (m + 1)) := by
  subst hx; exact foldr_step hctx hst hm hq hd

end FoldrSteps

/-! ## `foldrB` tail, `ExprOK_foldrB`, and `GenOK` / `GenW` -/

section FoldrTail

variable {S : Sig} {O : Ops S} {w : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs}

/-- Deterministic model of `[oE, oE + (lf + 38))` for `foldrB`. -/
@[expose] def foldrG {α : Type} (K dst oE lf : Nat) (Ls : List α)
    (G : α × Nat → RAMCfg numRegs → RAMCfg numRegs) (c : RAMCfg numRegs) : RAMCfg numRegs :=
  let cE := execs (foldrEntry K dst) c
  match Ls.reverse.zipIdx with
  | [] => goto cE (oE + (lf + 38))
  | y :: ys =>
      let cFP := execs foldrFillPre (goto cE (oE + 10))
      let cFill := fillG (oE + 13) Ls.length cFP
      let cInit := execs initDW cFill
      dwFn (oE + 22) ((oE + 22) + (lf + 15 + 1)) G y ys cInit

theorem foldr_tail {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {Γ : List (Ty S)} {t u : Ty S}
    (f : Expr O (t :: u :: Γ) u) (ρ : Env Γ) (offs : Slots) (hb dst room K H : Nat)
    (L Ls : List t.denote) (z0 : u.denote) (tf : t.denote → u.denote → Nat) (oE lf : Nat)
    (gF : t.denote → u.denote → RAMCfg numRegs → RAMCfg numRegs)
    (hf : ∀ x acc, BlockSpec (spec := spec) w M p (oE + 22) lf
      (fun c => FramePre w enc (.cons x (.cons acc ρ)) ((dst + 3) :: dst :: offs)
        hb (dst + 4) (room - 4) (tf x acc) c ∧ exprFitsW w enc f (.cons x (.cons acc ρ)))
      (fun c c' => c' = gF x acc c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc u hb (dst + 4) (room - 4) (tf x acc) c (f.eval (.cons x (.cons acc ρ))) c')
      (tf x acc) (fun c => pure (some (gF x acc c))))
    (hE : BlockAt p oE (foldrEntry K dst))
    (hbr0 : p[oE + 9]? = some (.branch (.lt r12 r6) (oE + (lf + 38))))
    (hFP : BlockAt p (oE + 10) foldrFillPre) (hFB : BlockAt p (oE + 13) fillBody)
    (hbrF : p[oE + 18]? = some (.branch (.lt regHp r12) (oE + 13)))
    (hInit : BlockAt p (oE + 19) initDW) (hPost : BlockAt p (oE + 22 + lf) (foldrPost dst))
    (hbr1 : p[oE + 22 + (lf + 15)]? = some (.branch (.lt r10 r11) (oE + 22)))
    (c₁ : RAMCfg numRegs)
    (hctx : FCtx (w := w) (enc := enc) ρ offs t u hb dst room K H c₁ L Ls z0 (fun x acc => f.eval (.cons x (.cons acc ρ))) tf)
    (hvL : ∀ x ∈ Ls, ValFitsW w enc t x) (hvZ : ValFitsW w enc u z0)
    (hff : ∀ (j : Nat) (x : t.denote), Ls[j]? = some x →
      exprFitsW w enc f (.cons x (.cons ((Ls.drop (j + 1)).foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) z0) ρ))) :
    let step := fun x acc => f.eval (.cons x (.cons acc ρ))
    let G : t.denote × Nat → RAMCfg numRegs → RAMCfg numRegs := fun y => execs (foldrPost dst) ∘ gF y.1 (foldrAcc step Ls z0 y.2)
    BlockSpec (spec := spec) w M p oE (lf + 38) (fun c => c = c₁)
      (fun c c' => c' = foldrG K dst oE lf Ls G c ∧ c'.queries = c₁.queries ∧
        FrameDiscipline w enc u hb dst room H c₁ (Ls.foldr step z0) c')
      (foldrT step tf Ls z0) (fun c => pure (some (foldrG K dst oE lf Ls G c))) := by
  set step : t.denote → u.denote → u.denote := fun x acc => f.eval (.cons x (.cons acc ρ))
  set G : t.denote × Nat → RAMCfg numRegs → RAMCfg numRegs := fun y => execs (foldrPost dst) ∘ gF y.1 (foldrAcc step Ls z0 y.2)
  have ⟨hroom, hpre, hrZ, hrL, hK, hLs, hH⟩ := hctx; obtain ⟨hkf, hhf, hb0, hwin, hbh⟩ := pre_fits hpre
  have hLlen := hrL.2.2.2.1
  have hlenLs : Ls.length = K - (K - L.length) := by subst hLs; simp only [List.length_take]; omega
  obtain ⟨em, efp, ehp, er3, er6, er8, er12, eqs⟩ := foldrEntry_exec K dst c₁
  rw [hLlen, ← hlenLs] at er12
  have hent := (straight_det (spec := spec) (w := w) (M := M) (foldrEntry K dst) hE).mono
    (Pre' := fun c => c.pc = oE ∧ c = c₁)
    (fun _ h => ⟨h.1, h.2 ▸ foldrEntry_safe K dst c₁ (by simpa using (hkf 0 (by omega)).1) (fits_one hpre) hK (hkf 1 (by omega)).2⟩)
    (fun _ _ _ h => h) le_rfl
  simp only [foldrEntry_length] at hent
  cases hz : Ls.reverse.zipIdx with
  | nil =>
      have hLs0 : Ls = [] := by have := congrArg List.length hz; simp at this; exact this
      have hall := seq_det hent (brSkip_true (.lt r12 r6) (L := lf + 29) (by convert hbr0 using 3; omega) (by omega))
        (fun _ _ hc _ => by subst hc; simp [condHolds, er12, er6, hLs0])
      rw [show 9 + (lf + 29) = lf + 38 by omega] at hall
      refine (hall.congr_f (fun _ _ => by simp only [foldrG, hz, show oE + 9 + (lf + 29) = oE + (lf + 38) by omega])).mono
        (fun _ h => h) ?_ (by simp [foldrT])
      rintro c _ ⟨-, rfl⟩ ⟨hpc, rfl, -, -⟩
      have hm0 : Mid dst room H c (goto (execs (foldrEntry K dst) c) (oE + 9 + (lf + 29))) :=
        ⟨by simp [goto_data, efp], by simp only [goto_data, ehp]; omega, by simp only [goto_data, ehp]; omega, fun _ _ _ => by simp [goto_data, em]⟩
      exact ⟨hpc, by simp only [foldrG, hz, show oE + 9 + (lf + 29) = oE + (lf + 38) by omega], eqs,
        hm0.discipline le_rfl (by simp only [hLs0, List.foldr_nil, goto_data, ehp, em]; exact hrZ)⟩
  | cons y ys =>
      have hn1 : 1 ≤ Ls.length := by have := congrArg List.length hz; simp at this; omega
      have hnL : Ls.length ≤ L.length := by subst hLs; simp
      obtain ⟨_, hy0, -⟩ := drop_zipIdx (k := 0) (by simpa using hz)
      have hEB := seq_det hent (brSkip_false (.lt r12 r6) hbr0 (by omega))
        (fun _ _ hc _ => by subst hc; simp only [condHolds, er12, er6, decide_eq_false_iff_not]; omega)
      rw [show 9 + 1 = 10 by omega] at hEB
      let cB := goto (execs (foldrEntry K dst) c₁) (oE + 10); let cFP := execs foldrFillPre cB
      have hS_FP := straight_det (spec := spec) (w := w) (M := M) foldrFillPre hFP; simp only [foldrFillPre_length] at hS_FP
      have hnH : Ls.length ≤ H := by have := foldrPreAlloc_le step tf Ls z0 0; simp only [foldrPreAlloc] at this; omega
      have hEFP := seq_det hEB hS_FP (fun _ _ hc _ => by
        subst hc; exact foldrFillPre_safe cB (by simp only [cB, goto_data, er3, er6, Nat.add_assoc]; exact (hkf 2 (by omega)).2)
          (by simp only [cB, goto_data, ehp, er12]; exact hhf Ls.length hnH))
      rw [show 10 + 3 = 13 by omega] at hEFP
      obtain ⟨fpm, fpfp, fphp, fpr3, fpr5, fpr6, fpr8, fpr12, fpqs⟩ := foldrFillPre_exec cB
      simp only [cB, goto_data, em, efp, ehp, er3, er6, er8, er12, Nat.add_assoc] at fpm fpfp fphp fpr3 fpr5 fpr6 fpr8 fpr12
      rw [show c₁.data.regs regFp + (dst + (1 + 1)) = c₁.data.regs regFp + (dst + 2) by omega] at fpm fpr5
      have hEFill := seq_det hEFP (fill_spec (spec := spec) (M := M) c₁ cFP hFB hbrF hrL hn1 hnL
        fphp fpr6 fpr8 fpr12 (fun a ha1 ha2 => by rw [fpm, Function.update_of_ne (by omega)]) (hhf Ls.length hnH)) (fun _ _ hc _ => by subst hc; rfl)
      rw [show 13 + 6 = 19 by omega] at hEFill
      let cFill := fillG (oE + 13) Ls.length cFP
      have hS_Init := straight_det (spec := spec) (w := w) (M := M) initDW hInit; simp only [initDW_length] at hS_Init
      have hSetup := seq_det hEFill hS_Init (fun _ _ hc hpost => by
        subst hc; obtain ⟨-, -, -, -, hr5_f, hr6_f, -, -, -⟩ := hpost.2
        exact initDW_safe cFill (by rw [hr5_f, hr6_f, fpr5, Nat.add_assoc]; exact (hkf 3 (by omega)).2))
      rw [show 19 + 3 = 22 by omega] at hSetup
      have hdw := backDW_spec (H0 := c₁.data.regs regHp) (Ls := Ls) (y := y) (ys := ys)
        G (fun y => tf y.1 (foldrAcc step Ls z0 y.2) + 15)
        (FoldrSt (w := w) (enc := enc) t u hb dst room c₁ Ls z0 step tf) (fun _ _ => True)
        (fun c => c.queries = c₁.queries ∧ FrameDiscipline w enc u hb dst room H c₁ (Ls.foldr step z0) c) hbr1 (by omega)
        (fun y ys => by
          have hF_b := (hf y.1 (foldrAcc step Ls z0 y.2)).mono
            (Pre' := fun c => c.pc = oE + 22 ∧ Ls.reverse.zipIdx.drop y.2 = y :: ys ∧ FoldrSt t u hb dst room c₁ Ls z0 step tf y.2 c)
            (fun _ h => by obtain ⟨hm, hy, -⟩ := drop_zipIdx h.2.1; rw [congrArg Prod.fst hy]; exact ⟨h.1, foldr_pre f hctx hvL hvZ hff h.2.2 hm⟩)
            (fun _ _ _ h => h) le_rfl
          have hS_P := straight_det (spec := spec) (w := w) (M := M) (foldrPost dst) hPost; simp only [foldrPost_length] at hS_P
          exact ((seq_det hF_b hS_P (fun _ _ hI hd => by
            obtain ⟨hm, hy, -⟩ := drop_zipIdx hI.1
            exact (foldr_step' hctx hI.2 hm (congrArg Prod.fst hy) hd.1 hd.2).1)).congr_f (fun _ _ => rfl)).mono
            (fun _ h => h)
            (by rintro _ _ ⟨-, hI⟩ ⟨hpc, rfl, hd, -⟩
                obtain ⟨hm, hy, hdrop⟩ := drop_zipIdx hI.1
                obtain ⟨-, hst', gr10, gr11⟩ := foldr_step' hctx hI.2 hm (congrArg Prod.fst hy) hd.1 hd.2
                exact ⟨hpc, rfl, hdrop, hm, hst', trivial, gr10, gr11⟩) le_rfl)
        (fun c ⟨hq', hm', _, hr', _, _, _⟩ _ => by
          simp only [foldrAcc, Nat.sub_self, List.drop_zero] at hr'; rw [hm'.1] at hr'
          have halloc_end := le_trans (foldrPreAlloc_le step tf Ls z0 Ls.length) hH
          have hm'g : Mid dst room H c₁ (goto c (oE + 22 + (lf + 15 + 1))) :=
            ⟨by simp [goto_data, hm'.1], by simp only [goto_data]; exact hm'.2.1,
             by simp only [goto_data]; have := hm'.2.2.1; omega, fun a ha hw => by simp only [goto_data]; exact hm'.2.2.2 a ha hw⟩
          exact ⟨hq', hm'g.discipline le_rfl (by simpa only [goto_data] using hr')⟩)
        (fun _ _ _ h => h)
      have hall := seq_det hSetup hdw (fun c _ hc hpost => by
        subst hc; obtain ⟨fq, ffp, fhp, fr3, fr5, fr6, fr7, fle, fj⟩ := hpost.1.2
        obtain ⟨im, ifp, ihp, iqs⟩ := initDW_exec cFill
        rw [fr3, fr5, fr6, fr7, fhp, fpr3, fpr5, show c.data.regs regFp + (dst + 2) + 1 = c.data.regs regFp + (dst + 3) by omega] at im
        show Ls.reverse.zipIdx.drop y.2 = y :: ys ∧ FoldrSt _ _ _ _ _ _ _ _ _ _ y.2 _
        rw [congrArg Prod.snd hy0]
        have hmid0 : Mid dst room (foldrPreAlloc step tf Ls z0 0) c (execs initDW cFill) :=
          ⟨ifp.trans (ffp.trans fpfp), by rw [ihp, fhp]; omega, by rw [ihp, fhp]; simp [foldrPreAlloc], fun a ha hw => by
            rw [im, Function.update_of_ne (by omega), Function.update_of_ne (by omega), fle a (by omega), fpm, Function.update_of_ne (by omega)]⟩
        refine ⟨by simpa using hz, iqs.trans (fq.trans (fpqs.trans eqs)), hmid0, by rw [ihp, fhp]; omega, ?_,
          fun j hj => by rw [im, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact fj j (by omega),
          by rw [ifp.trans (ffp.trans fpfp), im, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
               fle _ (by omega), fpm, Function.update_self],
          fun _ => by rw [ifp.trans (ffp.trans fpfp)]; exact ⟨by rw [im, Function.update_of_ne (by omega), Function.update_self]; omega, by rw [im, Function.update_self]; rfl⟩⟩
        simp only [foldrAcc, Nat.sub_zero, List.drop_length, List.foldr_nil]; rw [ifp.trans (ffp.trans fpfp)]
        rw [show (execs initDW cFill).data.mem (c.data.regs regFp + dst) = c.data.mem (c.data.regs regFp + dst) by
          rw [im, Function.update_of_ne (by omega), Function.update_of_ne (by omega), fle _ (by omega), fpm, Function.update_of_ne (by omega)]]
        exact Repr_transfer w enc (agree_of_mid hmid0 hwin) hmid0.2.1 u _ _ hrZ)
      rw [show 22 + (lf + 15 + 1) = lf + 38 by omega] at hall
      refine (hall.congr_f (fun _ _ => by simp only [foldrG, hz]; rfl)).mono (fun _ h => h)
        (by rintro _ _ ⟨-, rfl⟩ ⟨hpc, rfl, -, hqF, hdF⟩; exact ⟨hpc, by simp only [foldrG, hz]; rfl, hqF, hdF⟩) ?_
      rw [dwTime_eq]
      have hlen : ys.length + 1 = Ls.length := by have := congrArg List.length hz; simp at this; omega
      have hsum1 : ((y :: ys).map (fun y => tf y.1 (foldrAcc step Ls z0 y.2) + 15)).sum + ys.length + 1 =
          (Ls.reverse.zipIdx.map (fun y => tf y.1 (foldrAcc step Ls z0 y.2) + 16)).sum := by
        rw [← hz, sum_map_add_const, sum_map_add_const]; have : Ls.reverse.zipIdx.length = Ls.length := by simp
        omega
      have hsum2 := rev_zipIdx_sum_foldrX step (fun x acc => tf x acc + 16) Ls z0
      have h16 := foldrX_add_const step tf 16 Ls z0; have h22 := foldrX_add_const step tf 22 Ls z0
      simp only [foldrT, foldrAcc] at hsum1 hsum2 h16 h22 ⊢; omega

/-- **`foldrB` expression contract.** -/
theorem ExprOK_foldrB {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u) (offs : Slots) (dst room o lz ll lf : Nat)
    (tz tl : Env Γ → Nat) (tf : Env (t :: u :: Γ) → Nat) (hroom : 5 ≤ room)
    (hz : ExprOK w M enc p o lz z offs dst room tz)
    (hl : ExprOK w M enc p (o + lz) ll l offs (dst + 1) (room - 1) tl)
    (hf : ExprOK w M enc p (o + lz + ll + 22) lf f ((dst + 3) :: dst :: offs) (dst + 4) (room - 4) tf)
    (hE : BlockAt p (o + lz + ll) (foldrEntry K dst))
    (hbr0 : p[o + lz + ll + 9]? = some (.branch (.lt r12 r6) (o + lz + ll + lf + 38)))
    (hFP : BlockAt p (o + lz + ll + 10) foldrFillPre) (hFB : BlockAt p (o + lz + ll + 13) fillBody)
    (hbrF : p[o + lz + ll + 18]? = some (.branch (.lt regHp r12) (o + lz + ll + 13)))
    (hInit : BlockAt p (o + lz + ll + 19) initDW) (hPost : BlockAt p (o + lz + ll + 22 + lf) (foldrPost dst))
    (hbr1 : p[o + lz + ll + lf + 37]? = some (.branch (.lt r10 r11) (o + lz + ll + 22))) :
    ExprOK w M enc p o (ll + lz + lf + 38) (.foldrB K l z f) offs dst room
      (fun ρ => tz ρ + tl ρ +
        foldrT (fun x acc => f.eval (.cons x (.cons acc ρ)))
          (fun x acc => tf (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ)) := by
  intro ρ hb ι spec _ _
  set L := l.eval ρ; set Ls := L.take K; set z0 := z.eval ρ
  set step : t.denote → u.denote → u.denote := fun x acc => f.eval (.cons x (.cons acc ρ))
  set tf' : t.denote → u.denote → Nat := fun x acc => tf (.cons x (.cons acc ρ))
  set T := tz ρ + tl ρ + foldrT step tf' Ls z0
  obtain ⟨gZ, hgZ⟩ := hz ρ hb (spec := spec); obtain ⟨gL, hgL⟩ := hl ρ hb (spec := spec)
  choose gF hgF using fun (pa : t.denote × u.denote) => hf (.cons pa.1 (.cons pa.2 ρ)) hb (spec := spec)
  let gF' : t.denote → u.denote → RAMCfg numRegs → RAMCfg numRegs := fun x acc => gF (x, acc)
  have hZ' := hgZ.mono (Pre' := fun c => c.pc = o ∧ (FramePre w enc ρ offs hb dst room T c ∧ exprFitsW w enc (.foldrB K l z f) ρ))
    (fun _ h => ⟨h.1, FramePre.mono_head h.2.1 (by omega), h.2.2.2.2.1⟩) (fun _ _ _ h => h) le_rfl
  have hL' := hgL.mono (Pre' := fun c => c.pc = o + lz ∧ (FramePre w enc ρ offs hb (dst + 1) (room - 1) (tl ρ + foldrT step tf' Ls z0) c ∧ exprFitsW w enc l ρ))
    (fun _ h => ⟨h.1, FramePre.mono_head h.2.1 (by omega), h.2.2⟩) (fun _ _ _ h => h) le_rfl
  have hZL := seq_det hZ' hL' (fun _ _ ⟨hF0, _, hfl, _, _⟩ hqZ =>
    ⟨FramePre.mono_head (pre_of_mid hF0 (Mid.ofDisc hqZ.2) (by omega) (by omega) (by omega)) (by omega), hfl⟩)
  let gT := foldrG K dst (o + lz + ll) lf Ls (fun y => execs (foldrPost dst) ∘ gF' y.1 (foldrAcc step Ls z0 y.2))
  have hTail : BlockSpec (spec := spec) w M p (o + lz + ll) (lf + 38)
      (fun c₁ => FCtx (w := w) (enc := enc) ρ offs t u hb dst room K (foldrT step tf' Ls z0) c₁ L Ls z0 step tf' ∧
        (∀ x ∈ Ls, ValFitsW w enc t x) ∧ ValFitsW w enc u z0 ∧
        (∀ j x, Ls[j]? = some x → exprFitsW w enc f (.cons x (.cons ((Ls.drop (j + 1)).foldr step z0) ρ))))
      (fun c₁ c' => c' = gT c₁ ∧ c'.queries = c₁.queries ∧ FrameDiscipline w enc u hb dst room (foldrT step tf' Ls z0) c₁ (Ls.foldr step z0) c')
      (foldrT step tf' Ls z0) (fun c₁ => pure (some (gT c₁))) :=
    blockSpec_pointwise (fun c₁ _ hpre =>
      (foldr_tail f ρ offs hb dst room K (foldrT step tf' Ls z0) L Ls z0 tf' (o + lz + ll) lf gF' (fun x acc => hgF (x, acc))
        hE (by rw [Nat.add_assoc (o + lz + ll) lf 38] at hbr0; exact hbr0) hFP hFB hbrF hInit hPost (by convert hbr1 using 2; omega)
        c₁ hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2).mono (fun _ h => h)
        (by rintro _ _ ⟨-, rfl⟩ ⟨hpc, h1, h2⟩; exact ⟨hpc, h1, h2⟩) le_rfl)
  rw [Nat.add_assoc] at hTail
  have hall := seq_det hZL hTail (fun c _ ⟨hF0, hK, hfl, hfz, hff⟩ ⟨⟨_, hdZ⟩, ⟨_, hdL⟩⟩ => by
    have hmZ := Mid.ofDisc hdZ; have hmL_sub := Mid.ofDisc hdL
    have hmL := hmL_sub.widen (dst := dst) (room := room) (by omega) (by omega)
    have hF1 : FramePre w enc ρ offs hb dst room (foldrT step tf' Ls z0) (gL (gZ c)) :=
      FramePre.mono_head (pre_of_mid hF0 (hmZ.trans hmL) (by omega) le_rfl le_rfl) (by omega)
    have hrZ₁ := repr_keep (j := dst) (dst' := dst + 1) (by omega) (by rw [hdZ.1]; have := hF0.2.2.2.1; omega)
      (by have := hF0.2.2.2.2.1; have := hmZ.2.1; omega) hmL_sub (disc_repr hdZ)
    exact ⟨⟨hroom, hF1, hrZ₁, disc_repr hdL, hK, rfl, le_rfl⟩,
      fun x hx => (exprFitsW_val w enc l ρ hF0.2.2.2.2.2.2 hfl).2 x (List.mem_of_mem_take hx),
      exprFitsW_val w enc z ρ hF0.2.2.2.2.2.2 hfz, hff⟩)
  rw [show lz + ll + (lf + 38) = ll + lz + lf + 38 by omega] at hall
  refine ⟨fun c => gT (gL (gZ c)), hall.mono (fun _ h => h) ?_ (by dsimp only [T, Ls, L, z0, step, tf']; omega)⟩
  rintro c _ _ ⟨hpc, rfl, ⟨⟨hqZ, hdZ⟩, ⟨hqL, hdL⟩⟩, ⟨hqT, hdT⟩⟩
  have hmZ := Mid.ofDisc hdZ; have hmL := (Mid.ofDisc hdL).widen (dst := dst) (room := room) (by omega) (by omega)
  have hmT := Mid.ofDisc hdT; have hrOut := disc_repr hdT; rw [hmT.1, hmL.1, hmZ.1] at hrOut
  exact ⟨hpc, rfl, hqT.trans (hqL.trans hqZ), (((hmZ.trans hmL).trans hmT).mono (by dsimp only [T, Ls, L, z0, step, tf']; omega)).discipline le_rfl hrOut⟩

end FoldrTail

section FoldrGen

variable {S : Sig} {O : Ops S} {w : Nat} {M : RAMMacros}
  {enc : (b : S.Base) → S.den b → List Bool} {B : Nat}

/-- Code generator for `Expr.foldrB K l z f` (`ExtCode.foldrB`). -/
@[expose] def codeFoldrB (K : Nat) (gl : Gen) (ll : Nat) (gz : Gen) (lz : Nat)
    (gf : Gen) (lf : Nat) : Gen := fun offs dst o =>
  gz offs dst o ++ gl offs (dst + 1) (o + lz) ++
    foldrEntry K dst ++ [.branch (.lt r12 r6) (o + lz + ll + lf + 38)] ++
    foldrFillPre ++ fillBody ++ [.branch (.lt regHp r12) (o + lz + ll + 13)] ++ initDW ++
    gf ((dst + 3) :: dst :: offs) (dst + 4) (o + lz + ll + 22) ++
    foldrPost dst ++ [.branch (.lt r10 r11) (o + lz + ll + 22)]

/-- Length of `codeFoldrB` (`ExtCode.foldrBLen`). -/
@[expose] def foldrBLen (_ ll lz lf : Nat) : Nat := ll + lz + lf + 38

/-- Window requirement of `codeFoldrB` (`ExtCode.foldrBReq`). -/
@[expose] def foldrBReq (_ rl rz rf : Nat) : Nat := max 5 (max rz (max (rl + 1) (rf + 4)))

theorem foldrBLen_le (K ll lz lf : Nat) : foldrBLen K ll lz lf ≤ ll + lz + lf + 52 := by
  simp only [foldrBLen]; omega

theorem codeFoldrB_length (K : Nat) {gl gz gf : Gen} {ll lz lf : Nat}
    (hlL : ∀ offs dst o, (gl offs dst o).length = ll) (hlZ : ∀ offs dst o, (gz offs dst o).length = lz)
    (hlF : ∀ offs dst o, (gf offs dst o).length = lf) (offs : Slots) (dst o : Nat) :
    (codeFoldrB K gl ll gz lz gf lf offs dst o).length = ll + lz + lf + 38 := by
  simp only [codeFoldrB, List.length_append, List.length_cons, List.length_nil, hlL, hlZ, hlF,
    foldrEntry_length, foldrFillPre_length, fillBody_length, initDW_length, foldrPost_length]; omega

theorem codeFoldrB_pieces {p : RAMProgram numRegs} {K ll lz lf dst o : Nat} {gl gz gf : Gen}
    {offs : Slots} (hlL : ∀ offs dst o, (gl offs dst o).length = ll)
    (hlZ : ∀ offs dst o, (gz offs dst o).length = lz) (hlF : ∀ offs dst o, (gf offs dst o).length = lf)
    (hblk : BlockAt p o (codeFoldrB K gl ll gz lz gf lf offs dst o)) :
    BlockAt p o (gz offs dst o) ∧ BlockAt p (o + lz) (gl offs (dst + 1) (o + lz)) ∧
    BlockAt p (o + lz + ll) (foldrEntry K dst) ∧
    p[o + lz + ll + 9]? = some (.branch (.lt r12 r6) (o + lz + ll + lf + 38)) ∧
    BlockAt p (o + lz + ll + 10) foldrFillPre ∧ BlockAt p (o + lz + ll + 13) fillBody ∧
    p[o + lz + ll + 18]? = some (.branch (.lt regHp r12) (o + lz + ll + 13)) ∧
    BlockAt p (o + lz + ll + 19) initDW ∧
    BlockAt p (o + lz + ll + 22) (gf ((dst + 3) :: dst :: offs) (dst + 4) (o + lz + ll + 22)) ∧
    BlockAt p (o + lz + ll + 22 + lf) (foldrPost dst) ∧
    p[o + lz + ll + lf + 37]? = some (.branch (.lt r10 r11) (o + lz + ll + 22)) := by
  simp only [codeFoldrB] at hblk
  have b10 := hblk.left; have b9 := b10.left; have b8 := b9.left; have b7 := b8.left
  have b6 := b7.left; have b5 := b6.left; have b4 := b5.left; have b3 := b4.left; have b2 := b3.left
  refine ⟨b2.left, blockAt_cast _ b2.right ?_, blockAt_cast _ b3.right ?_,
    BlockAt.singleton (blockAt_cast _ b4.right ?_), blockAt_cast _ b5.right ?_, blockAt_cast _ b6.right ?_,
    BlockAt.singleton (blockAt_cast _ b7.right ?_), blockAt_cast _ b8.right ?_, blockAt_cast _ b9.right ?_,
    blockAt_cast _ b10.right ?_, BlockAt.singleton (blockAt_cast _ hblk.right ?_)⟩ <;>
    (simp only [List.length_append, List.length_cons, List.length_nil, hlZ, hlL, hlF,
      foldrEntry_length, foldrFillPre_length, fillBody_length, initDW_length, foldrPost_length]; try omega)

/-- **`foldrB` generator** (parametric in `B`, valid for any `22 ≤ B`, e.g. `B = 28` or `B = 35`). -/
theorem gen_foldrB {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u) {gl gz gf : Gen} {ll rl lz rz lf rf : Nat}
    {Xl Xz : Env Γ → Nat} {Xf : Env (t :: u :: Γ) → Nat}
    (hl : GenOK w M enc B gl ll rl Xl l) (hz : GenOK w M enc B gz lz rz Xz z)
    (hf : GenOK w M enc B gf lf rf Xf f) (hB22 : 22 ≤ B) :
    GenOK w M enc B (codeFoldrB K gl ll gz lz gf lf) (foldrBLen K ll lz lf) (foldrBReq K rl rz rf)
      (fun ρ => Xl ρ + Xz ρ + foldrX (fun x acc => f.eval (.cons x (.cons acc ρ)))
        (fun x acc => Xf (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ))
      (Expr.foldrB K l z f) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hl; obtain ⟨hlZ, tZ, hbZ, okZ⟩ := hz; obtain ⟨hlF, tF, hbF, okF⟩ := hf
  refine ⟨codeFoldrB_length K hlL hlZ hlF,
    fun ρ => tZ ρ + tL ρ + foldrT (fun x acc => f.eval (.cons x (.cons acc ρ)))
      (fun x acc => tF (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ), fun ρ => ?_,
    fun p offs dst room o hr hblk => by
      simp only [foldrBReq] at hr; obtain ⟨hZ, hL, hE, hbr0, hFP, hFB, hbrF, hInit, hF, hPost, hbr1⟩ := codeFoldrB_pieces hlL hlZ hlF hblk
      exact ExprOK_foldrB K l z f offs dst room o lz ll lf tZ tL tF (by omega)
        (okZ p offs dst room o (by omega) hZ) (okL p offs (dst + 1) (room - 1) (o + lz) (by omega) hL)
        (okF p ((dst + 3) :: dst :: offs) (dst + 4) (room - 4) (o + lz + ll + 22) (by omega) hF)
        hE hbr0 hFP hFB hbrF hInit hPost hbr1⟩
  simp only [foldrT, Expr.cost]
  set step := fun x acc => f.eval (.cons x (.cons acc ρ)); set Ls := (l.eval ρ).take K
  have hfx := foldrX_le_linear step (g := fun x acc => tF (.cons x (.cons acc ρ)) + 22)
    (X := fun x acc => Xf (.cons x (.cons acc ρ))) (c := B * f.cost + 22)
    (fun x acc => by have := hbF (.cons x (.cons acc ρ)); omega) Ls (z.eval ρ)
  have hprod := gen_cost_aux (fc := f.cost) hB22 (show Ls.length ≤ K from List.length_take_le K (l.eval ρ))
  have hmul : B * (l.cost + z.cost + K * (f.cost + 1) + 1) = B * l.cost + B * z.cost + B * (K * (f.cost + 1)) + B := by
    simp only [Nat.mul_add, Nat.mul_one]
  have := hbL ρ; have := hbZ ρ; omega

/-- Specialization of `gen_foldrB` to `B = 28` matching `ExtOK.foldrB_ok`. -/
theorem foldrB_ok {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat)
    (gz : Gen) (lz rz : Nat) (Xz : Env Γ → Nat) (gf : Gen) (lf rf : Nat) (Xf : Env (t :: u :: Γ) → Nat)
    (hl : GenOK w M enc 28 gl ll rl Xl l) (hz : GenOK w M enc 28 gz lz rz Xz z)
    (hf : GenOK w M enc 28 gf lf rf Xf f) :
    GenOK w M enc 28 (codeFoldrB K gl ll gz lz gf lf) (foldrBLen K ll lz lf) (foldrBReq K rl rz rf)
      (fun ρ => Xl ρ + Xz ρ + foldrX (fun x acc => f.eval (.cons x (.cons acc ρ)))
        (fun x acc => Xf (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ))
      (Expr.foldrB K l z f) := gen_foldrB K l z f hl hz hf (by omega)

/-- Specialization of `gen_foldrB` to `B = 35` matching `ExtOK.foldrB_ok` at `B = 35`. -/
theorem foldrB_ok35 {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat)
    (gz : Gen) (lz rz : Nat) (Xz : Env Γ → Nat) (gf : Gen) (lf rf : Nat) (Xf : Env (t :: u :: Γ) → Nat)
    (hl : GenOK w M enc 35 gl ll rl Xl l) (hz : GenOK w M enc 35 gz lz rz Xz z)
    (hf : GenOK w M enc 35 gf lf rf Xf f) :
    GenOK w M enc 35 (codeFoldrB K gl ll gz lz gf lf) (foldrBLen K ll lz lf) (foldrBReq K rl rz rf)
      (fun ρ => Xl ρ + Xz ρ + foldrX (fun x acc => f.eval (.cons x (.cons acc ρ)))
        (fun x acc => Xf (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ))
      (Expr.foldrB K l z f) := gen_foldrB K l z f hl hz hf (by omega)

theorem wideSum_foldrEntry {N K dst : Nat} (hN : 15 ≤ N) (hd : dst ≤ N) :
    wideSum N (foldrEntry K dst) ≤ 2 * bits K + 2 := by
  change wideSum N ([.const r2 dst, .bin .add r2 regFp r2, .const r6 1, .bin .add r3 r2 r6, .load r8 r3, .load r5 r8] ++
    [RAMInstr.const r9 K, .bin .sub r12 r9 r5] ++ [.bin .sub r12 r9 r12]) ≤ _
  exact wideSum_lit hN r9 K (by sp_tac) trivial (by sp_tac)

/-- **`foldrB` code-size bound** (`ExtW.foldrB`). -/
theorem genW_foldrB {N : Nat} (hN : 15 ≤ N) (K : Nat) (gl : Gen) (ll rl Ll : Nat)
    (gz : Gen) (lz rz Lz : Nat) (gf : Gen) (lf rf Lf : Nat)
    (hL : GenW N gl ll rl Ll) (hZ : GenW N gz lz rz Lz) (hF : GenW N gf lf rf Lf) :
    GenW N (codeFoldrB K gl ll gz lz gf lf) (foldrBLen K ll lz lf) (foldrBReq K rl rz rf)
      (2 * bits K + 2 + Ll + Lz + Lf) := by
  intro offs dst o ho hd hl; simp only [foldrBLen, foldrBReq] at hd hl ⊢
  obtain ⟨h1, h2⟩ := hZ offs dst o ho (by omega) (by omega)
  obtain ⟨h3, h4⟩ := hL offs (dst + 1) (o + lz) ho (by omega) (by omega)
  obtain ⟨h5, h6⟩ := hF ((dst + 3) :: dst :: offs) (dst + 4) (o + lz + ll + 22)
    (offs_cons (by omega) (offs_cons (by omega) ho)) (by omega) (by omega)
  have eE := wideSum_foldrEntry (K := K) hN (dst := dst) (by omega)
  have eB0 := wideSum_branch hN (.lt r12 r6) (t := o + lz + ll + lf + 38) (by omega)
  have eBF := wideSum_branch hN (.lt regHp r12) (t := o + lz + ll + 13) (by omega)
  have eB1 := wideSum_branch hN (.lt r10 r11) (t := o + lz + ll + 22) (by omega)
  have eFP : wideSum N foldrFillPre = 0 := wideSum_of_smallP hN (by simp only [foldrFillPre]; sp_tac)
  have eFB : wideSum N fillBody = 0 := wideSum_of_smallP hN (by simp only [fillBody]; sp_tac)
  have eIn : wideSum N initDW = 0 := wideSum_of_smallP hN (by simp only [initDW]; sp_tac)
  have ePo : wideSum N (foldrPost dst) = 0 := wideSum_of_smallP hN (by simp only [foldrPost]; sp_tac)
  simp only [codeFoldrB, List.length_append, List.length_cons, List.length_nil, wideSum_append,
    h1, h3, h5, foldrEntry_length, foldrFillPre_length, fillBody_length, initDW_length, foldrPost_length,
    eB0, eFP, eFB, eBF, eIn, ePo, eB1]
  exact ⟨by omega, by omega⟩

end FoldrGen

end Computational.Proofs.WordRAM.Compile.Templates.ListMap
