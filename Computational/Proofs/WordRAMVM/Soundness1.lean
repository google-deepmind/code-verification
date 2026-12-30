/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Specifications.MainSecurity.RAMAdversaryNative
public import Computational.Proofs.WordRAMVM.ISA  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.InterpreterBulk  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.Bank0Trampoline  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.Stdlib.Transducer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.RamLib.Run
import Computational.Proofs.WordRAM.RamLib.Instr
import Computational.Proofs.WordRAM.RamLib.Control
import Computational.Proofs.WordRAM.Compile.QueryG

/-!
# WordRAMVM Soundness Building Blocks (`Soundness1`)

Low-level foundations for `Computational.Proofs.WordRAMVM.Soundness`:

1. **`specAnsAt` transport & `ramRunHaltsAt_of_ramRunWithin`**: exact commutation of
   `simulateQ (restrictAnsAt ansB)` with `ramStep`, `ramStepWithin`, `ramRunWithin`, `vmStep`,
   `vmRun`, and `vmRunWithAdv`; region bridge `ramRunWithin_runIn_le`; and one-shot reduction
   from non-faulting `ramRunWithin` support to step-inductive `ramRunHaltsAt`.
2. **Native macro-free glue blocks**:
   - `zeroRangeProg` (8 insns, `5 * len + 4` steps): zeroes a contiguous memory slice.
   - `initInputCopy1` (44 insns, `12 * nw + 41` steps): copies `ramLoad` input from Bank 0 into
     VM heap `[vmBase + frameBase + hp₀ ..)`, zeroes Bank 0 `[0 .. nw]`, and initializes VM
     control slots (`curFn`, `fp`, `hp`) and entry registers `(r1, r2)`.
   - `vmYieldReturnBlock` (33 or 37 insns, `≤ 36` steps): copies yielded Bank-0 control slots
     `vmBase + 4..8` back into VM frame `r0..r4` (optionally clamping halt length to `1` for
     `Bool` adversaries) and jumps to `loopPC`.
   - `vmPauseHaltBlock` (13 insns, `7 * backupLen + 7 + wordsFor w len` steps): saves Bank 0
     `[0 .. backupLen)` into `[vmBase + 16 ..)` before executing native `RAMInstr.halt` for
     Stage 1 of `TargetRAMWithin2`.
   - `stage2Prelude` (52 insns, `7 * nw₂ + 7 * backupLen + 40` steps): copies Stage-2 `ramLoad`
     input onto the live VM heap, restores Bank 0 `[0 .. backupLen)` from `[vmBase + 16 ..)`,
     and resets `(curFn, pc, fp, hp, csp, r1, r2)` for Stage-2 entry without re-running
     `vmBootLoader`.
3. **Bank-0 adversary bridge (`bank0CoroRefines_of_gameAdv`)**: lifts any `GameAdvRAMWithinAt`
   adversary program `pA` (via `Bank0Trampoline.advRunUntilYield`) into a `Bank0CoroRefines`
   witness matching `Stdlib.Transducer.vmRunWithAdv`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.Soundness1

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec Fits RAMBinOp RAMCond RAMInstr RAMProgram
  RAMData RAMCfg RAMStep RAMMacros RAMSnapshot bitsToNat natToBits natFieldBits ramInstrBits
  ramProgramBits wordsFor packBitsAux packBits wordBits unpackWords writeWords ramStep ramStepWithin
  ramRunWithin ramLoad ramRunPhase evalOracleRAM evalRAMPhase ramLiftCoins ramInstrPreCost
  ShortAnsAt specAnsAt restrictAnsAt supportAnsAt eqOnAnsAt ramQueryPreOK ramRunHaltsAt
  RAMPhaseHaltsStepAt ramCanonQueriesWhere RAMPhaseCanonQueriesWhere RAMComputesWithinCanonWhere
  GameAdvRAMWithinAt)
open Computational.Proofs.WordRAMVM.ISA (VMProg VMState VMResult memCopyRange fetchInstr
  vmQueryStep vmStep vmRun)
open Computational.Proofs.WordRAMVM.InterpreterBulk (vmReg VMLayout VMStateRel initVMState
  MacroFree macroFree_append sum_ramInstrBits_le natFieldBits_mono natFieldBits_le_of_lt_pow
  natFieldBits_le_10_of_lt_16 blockSpec_seqDet copyFwdProg copyFwdProg_length
  copyFwdProg_macroFree copyFwdProg_instrBits copyFwdProg_spec programLoaded_congr
  callStackLoaded_congr)
open Computational.Proofs.WordRAMVM.Bank0Trampoline (shiftReg slotAdvSite slotQPtr slotQLen
  slotOutPtr slotOutLen controlSlots haltSlots numQueries queriesBefore AdvYield advRunUntilYield
  AdvBurstSafe AdvStateRel advRunUntilYield_post ramRunWithin_eq_advRunUntilYield
  ramRunHaltsAt_advBurstSafe)
open Computational.Proofs.WordRAMVM.Stdlib.Transducer (liftCoins CoupledOnAns CompYield splitBurst
  Bank0YieldOp AdvCursor VMCoroResult setYieldRegs vmRunWithAdv ValUnpacked Bank0CoroRefines)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some obind_pure_none obind_assoc
  obind_congr mem_support_obind ramRunWithin_succ ramRunWithin_zero runIn runInK InR runIn_out
  runIn_deadline runIn_step runIn_sub runIn_some mem_support_ramStep_of_ramStepWithin
  ramInstrPreCost_le_of_next)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (adv goto condHolds ramStep_const ramStep_copy
  ramStep_bin ramStep_load ramStep_store ramStep_jump ramStep_branch spec_const spec_copy spec_bin
  spec_load spec_store spec_jump)
open Computational.Proofs.WordRAM.RamLib.Control (jumpAfter ite_spec loopModel loop_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (unpackWords_writeWords_packBits)

public section

private theorem wordsFor_pos_mul {w n : Nat} (hw : 0 < w) : n ≤ wordsFor w n * w := by
  simp only [wordsFor, Nat.ne_of_gt hw, ↓reduceIte]
  have hdm := Nat.div_add_mod (n + w - 1) w
  have hml : (n + w - 1) % w ≤ w - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt (n + w - 1) hw)
  have hsum : n + (w - 1) = (n + w - 1) / w * w + (n + w - 1) % w := by
    rw [← Nat.add_sub_assoc hw, Nat.mul_comm ((n + w - 1) / w) w, hdm]
  exact Nat.le_of_add_le_add_right (hsum ▸ Nat.add_le_add_left hml _)

private theorem wordsFor_zero {w : Nat} (hw : 0 < w) : wordsFor w 0 = 0 := by
  simp only [wordsFor, Nat.ne_of_gt hw, ↓reduceIte, Nat.zero_add]
  exact Nat.div_eq_of_lt (Nat.sub_lt hw Nat.zero_lt_one)

private theorem wordsFor_cons_eq {w : Nat} (hw : 0 < w) (b : Bool) (bs : List Bool) :
    wordsFor w (b :: bs).length = wordsFor w ((b :: bs).drop w).length + 1 := by
  simp only [wordsFor, Nat.ne_of_gt hw, ↓reduceIte, List.length_drop, List.length_cons]
  rw [Nat.add_right_comm bs.length 1 w, Nat.add_sub_cancel, Nat.add_div_right bs.length hw]
  congr 1
  by_cases hle : bs.length + 1 ≤ w
  · rw [Nat.div_eq_of_lt (Nat.lt_of_succ_le hle), Nat.sub_eq_zero_of_le hle, Nat.zero_add,
        Nat.div_eq_of_lt (Nat.sub_lt hw Nat.zero_lt_one)]
  · rw [Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_of_not_ge hle)), Nat.add_sub_cancel]

private theorem packBitsAux_length {w fuel : Nat} (hw : 0 < w) (bs : List Bool)
    (hf : wordsFor w bs.length ≤ fuel) : (packBitsAux w fuel bs).length = wordsFor w bs.length := by
  induction fuel generalizing bs with
  | zero => simp [packBitsAux, Nat.eq_zero_of_le_zero hf]
  | succ fuel ih =>
      cases bs with
      | nil => simp [packBitsAux, wordsFor_zero hw]
      | cons b bs' =>
          have hwf := wordsFor_cons_eq hw b bs'
          rw [hwf]; simp only [packBitsAux, List.length_cons]
          rw [ih ((b :: bs').drop w) (Nat.le_of_succ_le_succ (by rw [hwf] at hf; exact hf))]

private theorem packBits_length {w : Nat} (hw : 0 < w) (bs : List Bool) :
    (packBits w bs).length = wordsFor w bs.length := packBitsAux_length hw bs (Nat.le_refl _)

private theorem unpackWords_length {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (a n : Nat) :
    (unpackWords w mem a n).length = n := by
  unfold unpackWords; rw [List.length_take, List.length_flatMap]
  have : ((List.range (wordsFor w n)).map fun i => (wordBits w (mem (a + i))).length).sum =
      wordsFor w n * w := by simp [wordBits, List.sum_replicate, Nat.mul_comm]
  rw [this]; exact Nat.min_eq_left (wordsFor_pos_mul hw)

private theorem unpackWords_getElem_zero {w : Nat} (hw : 0 < w) (mem : Nat → Nat) (a n : Nat)
    (hn : 0 < n) :
    (unpackWords w mem a n)[0]'(by rw [unpackWords_length hw]; exact hn) = (mem a).testBit 0 := by
  have hpos : 0 < wordsFor w n := Nat.pos_of_ne_zero fun h0 =>
    Nat.not_lt.mpr (by simpa [h0] using wordsFor_pos_mul (n := n) hw) hn
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  obtain ⟨w', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [unpackWords, hk, List.range_succ_eq_map, List.flatMap_cons, wordBits, Nat.add_zero,
    List.ofFn_succ, Fin.val_zero, List.cons_append, List.take_succ_cons, List.getElem_cons_zero]

/-! ## 1. `specAnsAt` BitCodec, Transport, and `ramRunHaltsAt` Bridge -/

/-- Answer-pair `BitCodec` on `specAnsAt W ansB` inheriting `encode` from `W`.
`ramStep` and `vmStep` only call `BitCodec.encode` on answer pairs, never `decode`. -/
scoped instance bitCodecSpecAnsAt {ι : Type} (W : OracleSpec ι)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansB : W.Domain → Nat) :
    BitCodec (Σ q : (specAnsAt W ansB).Domain, (specAnsAt W ansB).Range q) where
  encode p := BitCodec.encode (⟨p.1, p.2.val⟩ : Σ q : W.Domain, W.Range q)
  decode _ := none

theorem liftCoins_eq_ramLiftCoins {ι : Type} (W : OracleSpec ι) :
    liftCoins W = ramLiftCoins W := by
  apply QueryImpl.ext
  intro u
  rfl

theorem simulateQ_restrictAnsAt_liftCoins {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansB : W.Domain → Nat) {α : Type} (m : OracleComp unifSpec α) :
    simulateQ (restrictAnsAt (spec := W) ansB) (simulateQ (liftCoins W) m) =
      simulateQ (liftCoins (specAnsAt W ansB)) m := by
  induction m with
  | pure x => rfl
  | queryBind u k ih =>
      change simulateQ (restrictAnsAt (spec := W) ansB)
        (liftCoins W u >>= fun v => simulateQ (liftCoins W) (k v)) =
        (liftCoins (specAnsAt W ansB) u >>= fun v => simulateQ (liftCoins (specAnsAt W ansB)) (k v))
      rw [simulateQ_bind]
      simp only [liftCoins]
      congr 1
      funext v
      exact ih v

theorem simulateQ_restrictAnsAt_ramLiftCoins {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansB : W.Domain → Nat) {α : Type} (m : OracleComp unifSpec α) :
    simulateQ (restrictAnsAt (spec := W) ansB) (simulateQ (ramLiftCoins W) m) =
      simulateQ (ramLiftCoins (specAnsAt W ansB)) m := by
  rw [← liftCoins_eq_ramLiftCoins, ← liftCoins_eq_ramLiftCoins]
  exact simulateQ_restrictAnsAt_liftCoins ansB m

/-- Pointwise congruence for `OracleComp` bind restricted to `support oa`. -/
theorem bind_congr_support {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {oa : OracleComp spec α} {f g : α → OracleComp spec β}
    (h : ∀ x ∈ support oa, f x = g x) : oa >>= f = oa >>= g :=
  OracleComp.bind_congr_of_forall_mem_support oa h

theorem simulateQ_restrictAnsAt_ramStep {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansB : W.Domain → Nat) {r : Nat} (w : Nat) (M : RAMMacros) (p : RAMProgram r) (c : RAMCfg r) :
    simulateQ (restrictAnsAt (spec := W) ansB) (ramStep (spec := W) w M p c) =
      ramStep (spec := specAnsAt W ansB) w M p c := by
  unfold ramStep
  cases hp : p[c.pc]? with
  | none => simp
  | some ins =>
      cases ins with
      | const d v => simp
      | copy d s => simp
      | bin f d i j => simp
      | load d a => simp
      | store a s => simp
      | jump t => simp
      | branch cnd t => simp
      | rand d s => simp [restrictAnsAt]
      | query ptr len out outLen =>
          dsimp only
          split
          · cases hdec : BitCodec.decode (α := W.Domain)
                (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
            | none => simp
            | some qr =>
                rw [simulateQ_bind]
                have hq : simulateQ (restrictAnsAt (spec := W) ansB)
                    (query (spec := unifSpec + W) (.inr qr.1)) =
                    Subtype.val <$> (query (spec := unifSpec + specAnsAt W ansB) (.inr qr.1) :
                      OracleComp (unifSpec + specAnsAt W ansB)
                        { a : W.Range qr.1 // ShortAnsAt W ansB qr.1 a }) := rfl
                rw [hq, map_eq_bind_pure_comp, bind_assoc]
                congr 1
                funext ans
                simp only [Function.comp_apply, pure_bind]
                have henc : BitCodec.encode (⟨qr.1, ans⟩ : Σ q : (specAnsAt W ansB).Domain, (specAnsAt W ansB).Range q) =
                    BitCodec.encode (⟨qr.1, ans.val⟩ : Σ q : W.Domain, W.Range q) := rfl
                rw [henc]
                split <;> simp
          · simp
      | «macro» id ptr len out outLen =>
          dsimp only
          split
          · simp only [simulateQ_bind, simulateQ_restrictAnsAt_ramLiftCoins]
            congr 1
            funext mb
            cases mb with
            | none => simp
            | some bs => simp
          · simp
      | halt ptr len => dsimp only; split <;> simp

theorem simulateQ_restrictAnsAt_ramStepWithin {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansB : W.Domain → Nat) {r : Nat} (w : Nat) (M : RAMMacros) (maxTime : Nat)
    (p : RAMProgram r) (c : RAMCfg r) :
    simulateQ (restrictAnsAt (spec := W) ansB) (ramStepWithin (spec := W) w M maxTime p c) =
      ramStepWithin (spec := specAnsAt W ansB) w M maxTime p c := by
  unfold ramStepWithin
  cases hp : p[c.pc]? with
  | none => simp
  | some ins =>
      dsimp only
      split
      · rw [simulateQ_bind, simulateQ_restrictAnsAt_ramStep]
        congr 1
        funext st
        cases st with
        | next c' => simp
        | halt out c' => simp
        | fault => simp
      · simp

theorem simulateQ_restrictAnsAt_ramRunWithin {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansB : W.Domain → Nat) {r : Nat} (w : Nat) (M : RAMMacros) (p : RAMProgram r)
    (maxTime : Nat) :
    ∀ (fuel : Nat) (c : RAMCfg r),
      simulateQ (restrictAnsAt (spec := W) ansB)
        (ramRunWithin (spec := W) w M p maxTime fuel c) =
        ramRunWithin (spec := specAnsAt W ansB) w M p maxTime fuel c
  | 0, _ => by simp [ramRunWithin]
  | fuel + 1, c => by
      simp only [ramRunWithin, simulateQ_bind, simulateQ_restrictAnsAt_ramStepWithin]
      congr 1
      funext st
      cases st with
      | next c' => exact simulateQ_restrictAnsAt_ramRunWithin ansB w M p maxTime fuel c'
      | halt out c' => simp
      | fault => simp

theorem simulateQ_restrictAnsAt_vmQueryStep {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansB : W.Domain → Nat) (w ptrReg lenReg outReg outLenReg : Nat) (st : VMState) :
    simulateQ (restrictAnsAt (spec := W) ansB)
      (vmQueryStep (W := W) w ptrReg lenReg outReg outLenReg st) =
      vmQueryStep (W := specAnsAt W ansB) w ptrReg lenReg outReg outLenReg st := by
  unfold vmQueryStep
  dsimp only
  split
  · cases hdec : BitCodec.decode (α := W.Domain)
        (unpackWords w st.mem (st.reg ptrReg) (st.reg lenReg)) with
    | none => simp
    | some qr =>
        rw [simulateQ_bind]
        have hq : simulateQ (restrictAnsAt (spec := W) ansB)
            (query (spec := unifSpec + W) (.inr qr.1)) =
            Subtype.val <$> (query (spec := unifSpec + specAnsAt W ansB) (.inr qr.1) :
              OracleComp (unifSpec + specAnsAt W ansB)
                { a : W.Range qr.1 // ShortAnsAt W ansB qr.1 a }) := rfl
        rw [hq, map_eq_bind_pure_comp, bind_assoc]
        congr 1
        funext ans
        simp only [Function.comp_apply, pure_bind]
        have henc : BitCodec.encode (⟨qr.1, ans⟩ : Σ q : (specAnsAt W ansB).Domain, (specAnsAt W ansB).Range q) =
            BitCodec.encode (⟨qr.1, ans.val⟩ : Σ q : W.Domain, W.Range q) := rfl
        rw [henc]
        split <;> simp
  · simp

theorem simulateQ_restrictAnsAt_vmStep {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansB : W.Domain → Nat) (w : Nat) (prog : VMProg) (st : VMState) :
    simulateQ (restrictAnsAt (spec := W) ansB) (vmStep (W := W) w prog st) =
      vmStep (W := specAnsAt W ansB) w prog st := by
  unfold vmStep
  cases hf : fetchInstr prog st.curFn st.pc with
  | none => simp
  | some ins =>
      cases ins with
      | const d imm => simp
      | mov d s => simp
      | bin op d a b => simp
      | load d base off => simp
      | store base off val => simp
      | alloc d nReg => simp
      | jmp tgt => simp
      | brEq a b tgt => simp
      | brLt a b tgt => simp
      | call fnId frameOff => simp
      | ret => cases st.callStack <;> simp
      | rand d boundReg => simp [restrictAnsAt]
      | query p l o ol =>
          simp only [simulateQ_bind, simulateQ_restrictAnsAt_vmQueryStep, simulateQ_pure]
      | yieldAdv => simp
      | bulk op d s l => simp
      | stop kind p l => cases kind <;> simp

theorem simulateQ_restrictAnsAt_vmRun {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansB : W.Domain → Nat) (w : Nat) (prog : VMProg) :
    ∀ (fuel : Nat) (st : VMState),
      simulateQ (restrictAnsAt (spec := W) ansB) (vmRun (W := W) w prog fuel st) =
        vmRun (W := specAnsAt W ansB) w prog fuel st
  | 0, _ => by simp [vmRun]
  | fuel + 1, st => by
      simp only [vmRun, simulateQ_bind, simulateQ_restrictAnsAt_vmStep]
      congr 1
      funext r?
      cases r? with
      | none => simp
      | some res =>
          cases res with
          | running st' => exact simulateQ_restrictAnsAt_vmRun ansB w prog fuel st'
          | halted _ _ _ => simp
          | paused _ _ _ => simp
          | yielded _ => simp

theorem simulateQ_restrictAnsAt_vmRunWithAdv {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {AdvSt : Type} (ansB : W.Domain → Nat) (w : Nat) (prog : VMProg)
    (burst : AdvSt → OracleComp unifSpec (Option (Bank0YieldOp AdvSt))) :
    ∀ (yf sf : Nat) (st : VMState) (cur : AdvCursor AdvSt),
      simulateQ (restrictAnsAt (spec := W) ansB)
        (vmRunWithAdv (W := W) w prog burst yf sf st cur) =
        vmRunWithAdv (W := specAnsAt W ansB) w prog burst yf sf st cur
  | 0, _, _, _ => by simp [vmRunWithAdv]
  | yf + 1, sf, st, cur => by
      simp only [vmRunWithAdv, simulateQ_bind, simulateQ_restrictAnsAt_vmRun]
      congr 1
      funext r?
      cases r? with
      | none => simp
      | some res =>
          cases res with
          | running _ => simp
          | halted _ _ _ => simp
          | paused _ _ _ => simp
          | yielded stY =>
              dsimp only
              split
              · simp
              · simp only [simulateQ_bind, simulateQ_restrictAnsAt_liftCoins]
                congr 1
                funext op?
                cases op? with
                | none => simp
                | some op =>
                    cases op with
                    | query site qPtr qLen outPtr b0 f =>
                        exact simulateQ_restrictAnsAt_vmRunWithAdv ansB w prog burst yf
                          (sf - (stY.steps - st.steps))
                          (setYieldRegs stY site qPtr qLen outPtr 0 b0) (.awaitingAns f)
                    | halt aPtr aLen b0 =>
                        exact simulateQ_restrictAnsAt_vmRunWithAdv ansB w prog burst yf
                          (sf - (stY.steps - st.steps))
                          (setYieldRegs stY 0 aPtr aLen 0 0 b0) .halted

/-- Every `OracleComp (unifSpec + specAnsAt W ansB)` has nonempty support whenever every query in
`W` admits at least one short answer. -/
theorem support_specAnsAt_nonempty {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansB : W.Domain → Nat}
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansB q a)
    {α : Type} (oa : OracleComp (unifSpec + specAnsAt W ansB) α) :
    (support oa).Nonempty := by
  induction oa with
  | pure x => exact ⟨x, by simp⟩
  | queryBind q k ih =>
      cases q with
      | inl u =>
          obtain ⟨y, hy⟩ := ih ⟨0, Nat.succ_pos u⟩
          exact ⟨y, by
            change y ∈ support (query (spec := unifSpec + specAnsAt W ansB) (.inl u) >>= k)
            rw [mem_support_bind_iff]
            exact ⟨⟨0, Nat.succ_pos u⟩, by simp, hy⟩⟩
      | inr qW =>
          obtain ⟨a, ha⟩ := hNE qW
          obtain ⟨y, hy⟩ := ih ⟨a, ha⟩
          exact ⟨y, by
            change y ∈ support (query (spec := unifSpec + specAnsAt W ansB) (.inr qW) >>= k)
            rw [mem_support_bind_iff]
            exact ⟨⟨a, ha⟩, by simp, hy⟩⟩

/-- Monotonicity and touched-card accounting of a single `ramStep` at `RAMMacros.none`. -/
theorem ramStep_mono_touched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : Nat} {w : Nat} {p : RAMProgram r} {c : RAMCfg r} {st : RAMStep r}
    (hs : st ∈ support (ramStep (spec := spec) w RAMMacros.none p c)) :
    match st with
    | .fault => True
    | .next c' =>
        c.time < c'.time ∧ c.queries ≤ c'.queries ∧
        c'.touched.card ≤ c.touched.card + (c'.time - c.time)
    | .halt _ c' =>
        c.time < c'.time ∧ c.queries ≤ c'.queries ∧
        c'.touched.card ≤ c.touched.card + (c'.time - c.time) := by
  unfold ramStep at hs
  cases hp : p[c.pc]? with
  | none => simp [hp] at hs; subst hs; trivial
  | some ins =>
      rw [hp] at hs
      cases ins with
      | const d v =>
          simp only [] at hs
          split at hs <;> simp at hs <;> subst hs <;> simp []
      | copy d s =>
          simp at hs; subst hs; simp []
      | bin f d i j =>
          simp only [] at hs
          split at hs <;> simp at hs <;> subst hs <;> simp []
      | load d a =>
          simp at hs; subst hs
          refine ⟨Nat.lt_succ_self _, le_rfl, ?_⟩
          have hcard := Finset.card_insert_le (c.data.regs a) c.touched
          dsimp only; omega
      | store a s =>
          simp at hs; subst hs
          refine ⟨Nat.lt_succ_self _, le_rfl, ?_⟩
          have hcard := Finset.card_insert_le (c.data.regs a) c.touched
          dsimp only; omega
      | jump t =>
          simp at hs; subst hs; simp []
      | branch cnd t =>
          simp at hs; subst hs; simp []
      | rand d s =>
          simp only [mem_support_bind_iff] at hs
          obtain ⟨v, _, hv⟩ := hs
          by_cases hf : Fits w v.val
          · simp only [hf, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hv
            subst hv; simp []
          · simp [hf] at hv; subst hv; trivial
      | query ptr len out outLen =>
          dsimp only at hs
          by_cases hf1 : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
          · simp only [hf1, ↓reduceIte] at hs
            cases hdec : BitCodec.decode (α := spec.Domain)
                (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
            | none => simp [hdec] at hs; subst hs; trivial
            | some qr =>
                simp only [hdec, mem_support_bind_iff] at hs
                obtain ⟨ans, _, hs2⟩ := hs
                by_cases hf2 : Fits w (BitCodec.encode (⟨qr.1, ans⟩ : Σ q : spec.Domain, spec.Range q)).length ∧
                    Fits w (c.data.regs out + (packBits w (BitCodec.encode (⟨qr.1, ans⟩ : Σ q : spec.Domain, spec.Range q))).length)
                · simp only [hf2, and_self, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hs2
                  subst hs2
                  dsimp only
                  refine ⟨by omega, by omega, ?_⟩
                  have h1 := Finset.card_union_le
                    (c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)))
                    (Finset.Ico (c.data.regs out) (c.data.regs out +
                      (packBits w (BitCodec.encode (⟨qr.1, ans⟩ : Σ q : spec.Domain, spec.Range q))).length))
                  have h2 := Finset.card_union_le c.touched
                    (Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)))
                  simp only [Nat.card_Ico, Nat.add_sub_cancel_left] at h1 h2
                  omega
                · simp [hf2] at hs2; subst hs2; trivial
          · simp [hf1] at hs; subst hs; trivial
      | «macro» id ptr len out outLen =>
          dsimp only at hs
          by_cases hf : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
          · simp only [hf, ↓reduceIte, RAMMacros.none, simulateQ_pure,
              mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hs
            obtain ⟨mb, rfl, hs2⟩ := hs
            simp at hs2; subst hs2; trivial
          · simp [hf] at hs; subst hs; trivial
      | halt ptr len =>
          dsimp only at hs
          by_cases hf : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
          · simp only [hf, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hs
            subst hs
            dsimp only
            refine ⟨by omega, le_rfl, ?_⟩
            have h1 := Finset.card_union_le c.touched
              (Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)))
            simp only [Nat.card_Ico, Nat.add_sub_cancel_left] at h1
            omega
          · simp [hf] at hs; subst hs; trivial

theorem ramStepWithin_mono_touched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : Nat} {w maxTime : Nat} {p : RAMProgram r} {c : RAMCfg r} {st : RAMStep r}
    (hs : st ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    match st with
    | .fault => True
    | .next c' =>
        c.time < c'.time ∧ c'.time ≤ maxTime ∧ c.queries ≤ c'.queries ∧
        c'.touched.card ≤ c.touched.card + (c'.time - c.time)
    | .halt _ c' =>
        c.time < c'.time ∧ c'.time ≤ maxTime ∧ c.queries ≤ c'.queries ∧
        c'.touched.card ≤ c.touched.card + (c'.time - c.time) := by
  unfold ramStepWithin at hs
  cases hp : p[c.pc]? with
  | none => simp [hp] at hs; subst hs; trivial
  | some ins =>
      simp only [hp] at hs
      by_cases hpre : c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ maxTime
      · simp only [hpre, ↓reduceIte, mem_support_bind_iff] at hs
        obtain ⟨s0, hs0, hs1⟩ := hs
        have hm := ramStep_mono_touched hs0
        cases s0 with
        | fault => simp at hs1; subst hs1; trivial
        | next c' =>
            dsimp only at hs1
            by_cases ht : c'.time ≤ maxTime
            · simp only [ht, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hs1
              subst hs1
              exact ⟨hm.1, ht, hm.2.1, hm.2.2⟩
            · simp [ht] at hs1; subst hs1; trivial
        | halt out c' =>
            dsimp only at hs1
            by_cases ht : c'.time ≤ maxTime
            · simp only [ht, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hs1
              subst hs1
              exact ⟨hm.1, ht, hm.2.1, hm.2.2⟩
            · simp [ht] at hs1; subst hs1; trivial
      · simp [hpre] at hs; subst hs; trivial

theorem ramRunWithin_queries_mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : Nat} {w maxTime : Nat} {p : RAMProgram r} :
    ∀ {fuel : Nat} {c c_end : RAMCfg r} {out : List Bool},
      some (out, c_end) ∈ support (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c) →
      c.queries ≤ c_end.queries
  | 0, _, _, _, h => by simp [ramRunWithin] at h
  | fuel + 1, c, c_end, out, h => by
      simp only [ramRunWithin, mem_support_bind_iff] at h
      obtain ⟨st, hst, h2⟩ := h
      have hm := ramStepWithin_mono_touched hst
      cases st with
      | fault => simp at h2
      | halt out' c' =>
          simp at h2; obtain ⟨rfl, rfl⟩ := h2
          exact hm.2.2.1
      | next c' =>
          exact le_trans hm.2.2.1 (ramRunWithin_queries_mono h2)

/-- If `ramStepWithin ... T` never faults from `c` and `T ≤ maxTime`, then `ramStepWithin ... maxTime`
and `ramStepWithin ... T` are identical. -/
theorem ramStepWithin_eq_of_le_no_fault {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : Nat} {w T maxTime : Nat} (hmax : T ≤ maxTime) {p : RAMProgram r} {c : RAMCfg r}
    (hnn : RAMStep.fault ∉ support (ramStepWithin (spec := spec) w RAMMacros.none T p c)) :
    ramStepWithin (spec := spec) w RAMMacros.none maxTime p c =
      ramStepWithin (spec := spec) w RAMMacros.none T p c := by
  unfold ramStepWithin at hnn ⊢
  cases hp : p[c.pc]? with
  | none => simp [hp] at hnn
  | some ins =>
      simp only [hp] at hnn ⊢
      have hpre : c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ T := by
        by_contra hgt
        simp [hgt] at hnn
      have hpreM : c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ maxTime := by
        omega
      simp only [hpre, hpreM, ↓reduceIte] at hnn ⊢
      refine bind_congr_support fun s hs => ?_
      cases s with
      | fault =>
          exact absurd ((mem_support_bind_iff _ _ _).mpr ⟨.fault, hs, by simp⟩) hnn
      | next c' =>
          have hle : c'.time ≤ T := by
            by_contra hgt
            exact hnn ((mem_support_bind_iff _ _ _).mpr ⟨.next c', hs, by simp [hgt]⟩)
          have hleM : c'.time ≤ maxTime := by omega
          simp [hle, hleM]
      | halt out c' =>
          have hle : c'.time ≤ T := by
            by_contra hgt
            exact hnn ((mem_support_bind_iff _ _ _).mpr ⟨.halt out c', hs, by simp [hgt]⟩)
          have hleM : c'.time ≤ maxTime := by omega
          simp [hle, hleM]

/-- **Fuel-invariant region bridge (`ramRunWithin_runIn_le`)**: whenever `maxTime ≤ c.time + F` and
`runIn` over `[lo, hi)` with deadline `T ≤ maxTime` never faults, `ramRunWithin` splits into
`runIn` followed by the continuation `g` — with no separate `K` accounting. -/
theorem ramRunWithin_runIn_le {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : Nat} (w : Nat) (p : RAMProgram r) (lo hi T maxTime : Nat) (hmax : T ≤ maxTime)
    {β : Type} (φ : Option (List Bool × RAMCfg r) → Option β)
    (g : RAMCfg r → OracleComp (unifSpec + spec) (Option β)) :
    ∀ (d : Nat) (c : RAMCfg r) (F : Nat),
      T - c.time ≤ d →
      maxTime ≤ c.time + F →
      none ∉ support (runIn (spec := spec) w RAMMacros.none p lo hi T c) →
      (∀ c', some c' ∈ support (runIn (spec := spec) w RAMMacros.none p lo hi T c) →
        ∀ F', maxTime ≤ c'.time + F' →
          φ <$> ramRunWithin (spec := spec) w RAMMacros.none p maxTime F' c' = g c') →
      φ <$> ramRunWithin (spec := spec) w RAMMacros.none p maxTime F c =
        obind (runIn (spec := spec) w RAMMacros.none p lo hi T c) g := by
  intro d
  induction d with
  | zero =>
      intro c F hd hF hnn hg
      by_cases hin : InR lo hi c.pc
      · have hnot : ¬ c.time < T := by omega
        rw [runIn_deadline w RAMMacros.none p lo hi T c hin hnot] at hnn
        exact absurd (by simp) hnn
      · rw [runIn_out w RAMMacros.none p lo hi T c hin] at hnn hg ⊢
        rw [obind_pure_some]
        exact hg c (by simp) F hF
  | succ d ih =>
      intro c F hd hF hnn hg
      by_cases hin : InR lo hi c.pc
      · by_cases hlt : c.time < T
        · obtain ⟨F', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : F ≠ 0)
          rw [runIn_step w RAMMacros.none p lo hi T c hin hlt] at hnn hg ⊢
          have hnf : RAMStep.fault ∉ support (ramStepWithin (spec := spec) w RAMMacros.none T p c) := by
            intro hf
            exact hnn ((mem_support_bind_iff _ _ _).mpr ⟨.fault, hf,
              by simp [Computational.Proofs.WordRAM.RamLib.Run.runInK]⟩)
          rw [ramRunWithin_succ, ramStepWithin_eq_of_le_no_fault hmax hnf,
            map_eq_bind_pure_comp, bind_assoc]
          unfold obind
          rw [bind_assoc]
          refine bind_congr_support fun st hst => ?_
          have hm := ramStepWithin_mono_touched hst
          cases st with
          | fault => exact absurd hst hnf
          | halt out c' =>
              exfalso
              exact hnn ((mem_support_bind_iff _ _ _).mpr ⟨.halt out c', hst,
                by simp [Computational.Proofs.WordRAM.RamLib.Run.runInK]⟩)
          | next c' =>
              have hlt1 : c.time < c'.time := hm.1
              have hnn' : none ∉ support (runIn (spec := spec) w RAMMacros.none p lo hi T c') := by
                intro h
                exact hnn ((mem_support_bind_iff _ _ _).mpr ⟨.next c', hst,
                  by simp [Computational.Proofs.WordRAM.RamLib.Run.runInK, hlt1, h]⟩)
              have hg' : ∀ c'', some c'' ∈ support (runIn (spec := spec) w RAMMacros.none p lo hi T c') →
                  ∀ F'', maxTime ≤ c''.time + F'' →
                    φ <$> ramRunWithin (spec := spec) w RAMMacros.none p maxTime F'' c'' = g c'' := by
                intro c'' hc'' F'' hF''
                apply hg c'' _ F'' hF''
                exact (mem_support_bind_iff _ _ _).mpr ⟨.next c', hst,
                  by simp [Computational.Proofs.WordRAM.RamLib.Run.runInK, hlt1, hc'']⟩
              have hrec := ih c' F' (by omega) (by omega) hnn' hg'
              simp only [Computational.Proofs.WordRAM.RamLib.Run.runInK, hlt1, ↓reduceIte]
              simpa [map_eq_bind_pure_comp, obind] using hrec
        · rw [runIn_deadline w RAMMacros.none p lo hi T c hin hlt] at hnn
          exact absurd (by simp) hnn
      · rw [runIn_out w RAMMacros.none p lo hi T c hin] at hnn hg ⊢
        rw [obind_pure_some]
        exact hg c (by simp) F hF

/-- **One-shot `ramRunHaltsAt` certificate from non-faulting `ramRunWithin`** (`memOK := fun _ => True`).
Eliminates all per-block `ramRunHaltsAt` inductions once `ramRunWithin` is proved total on
`supportAnsAt ansB`. -/
theorem ramRunHaltsAt_of_ramRunWithin {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r : Nat} {w maxTime Q S : Nat} {p : RAMProgram r} {ansB : W.Domain → Nat}
    {post : List Bool → RAMSnapshot r → Prop}
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansB q a) :
    ∀ {fuel : Nat} {c : RAMCfg r},
      c.touched.card + (maxTime - c.time) ≤ S →
      (∀ o ∈ supportAnsAt (spec := W) ansB (ramRunWithin (spec := W) w RAMMacros.none p maxTime fuel c),
        ∃ out c', o = some (out, c') ∧ c'.queries ≤ Q ∧ post out ⟨c'.data, c'.touched⟩) →
      ramRunHaltsAt W w p maxTime Q S ansB (fun _ => True) post fuel c
  | 0, c, _, hSup => by
      have hnone : none ∈ supportAnsAt (spec := W) ansB
          (ramRunWithin (spec := W) w RAMMacros.none p maxTime 0 c) := by
        simp [supportAnsAt, ramRunWithin]
      obtain ⟨_, _, hEq, _, _⟩ := hSup none hnone
      cases hEq
  | fuel + 1, c, hS, hSup => by
      have hSup' : ∀ o ∈ support (ramRunWithin (spec := specAnsAt W ansB) w RAMMacros.none p maxTime (fuel + 1) c),
          ∃ out c', o = some (out, c') ∧ c'.queries ≤ Q ∧ post out ⟨c'.data, c'.touched⟩ := by
        intro o ho
        apply hSup o
        unfold supportAnsAt
        rwa [simulateQ_restrictAnsAt_ramRunWithin]
      obtain ⟨st0, hst0⟩ := support_specAnsAt_nonempty hNE
        (ramStepWithin (spec := specAnsAt W ansB) w RAMMacros.none maxTime p c)
      have hst0_nf : st0 ≠ .fault := by
        intro hfault
        have hnone : none ∈ support (ramRunWithin (spec := specAnsAt W ansB) w RAMMacros.none p maxTime (fuel + 1) c) := by
          rw [ramRunWithin_succ, mem_support_bind_iff]
          exact ⟨.fault, hfault ▸ hst0, by simp⟩
        obtain ⟨_, _, hEq, _, _⟩ := hSup' none hnone
        cases hEq
      have htime : c.time ≤ maxTime := by
        unfold ramStepWithin at hst0
        cases hp : p[c.pc]? with
        | none => simp [hp] at hst0; exact absurd hst0 hst0_nf
        | some ins =>
            simp only [hp] at hst0
            by_cases hpre : c.time + ramInstrPreCost w RAMMacros.none ins c.data.regs ≤ maxTime
            · omega
            · simp [hpre] at hst0; exact absurd hst0 hst0_nf
      have hq : c.queries ≤ Q := by
        obtain ⟨o0, ho0⟩ := support_specAnsAt_nonempty hNE
          (ramRunWithin (spec := specAnsAt W ansB) w RAMMacros.none p maxTime (fuel + 1) c)
        obtain ⟨out0, c_end, rfl, hqEnd, _⟩ := hSup' o0 ho0
        exact le_trans (ramRunWithin_queries_mono ho0) hqEnd
      have hcard : c.touched.card ≤ S := by omega
      have hqPre : ramQueryPreOK w p Q S (fun _ => True) c := by
        unfold ramQueryPreOK
        cases hp : p[c.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query ptr len out outLen =>
                have hpre : c.time + 1 + wordsFor w (c.data.regs len) ≤ maxTime := by
                  unfold ramStepWithin at hst0
                  simp only [hp, ramInstrPreCost] at hst0
                  by_cases hpre' : c.time + (1 + wordsFor w (c.data.regs len)) ≤ maxTime
                  · omega
                  · simp [hpre'] at hst0; exact absurd hst0 hst0_nf
                have hqPlus : c.queries + 1 ≤ Q := by
                  unfold ramStepWithin at hst0
                  simp only [hp, ramInstrPreCost,
                    show c.time + (1 + wordsFor w (c.data.regs len)) ≤ maxTime by omega,
                    ↓reduceIte, mem_support_bind_iff] at hst0
                  obtain ⟨s1, hs1, hs2⟩ := hst0
                  have hs1_q : ∃ c1, s1 = .next c1 ∧ c1.queries = c.queries + 1 := by
                    simp only [ramStep, hp] at hs1
                    by_cases hf1 : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
                    · simp only [hf1, ↓reduceIte] at hs1
                      cases hdec : BitCodec.decode (α := W.Domain)
                          (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                      | none => simp [hdec] at hs1; subst hs1; simp at hs2; exact absurd hs2 hst0_nf
                      | some qr =>
                          simp only [hdec, mem_support_bind_iff] at hs1
                          obtain ⟨ans, _, hs1''⟩ := hs1
                          by_cases hf2 : Fits w (BitCodec.encode (⟨qr.1, ans⟩ : Σ q : (specAnsAt W ansB).Domain, (specAnsAt W ansB).Range q)).length ∧
                              Fits w (c.data.regs out + (packBits w (BitCodec.encode (⟨qr.1, ans⟩ : Σ q : (specAnsAt W ansB).Domain, (specAnsAt W ansB).Range q))).length)
                          · simp only [hf2, and_self, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hs1''
                            exact ⟨_, hs1'', rfl⟩
                          · simp [hf2] at hs1''; subst hs1''; simp at hs2; exact absurd hs2 hst0_nf
                    · simp [hf1] at hs1; subst hs1; simp at hs2; exact absurd hs2 hst0_nf
                  obtain ⟨c1, rfl, hq1⟩ := hs1_q
                  dsimp only at hs2
                  by_cases ht : c1.time ≤ maxTime
                  · simp only [ht, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hs2
                    subst hs2
                    obtain ⟨o1, ho1⟩ := support_specAnsAt_nonempty hNE
                      (ramRunWithin (spec := specAnsAt W ansB) w RAMMacros.none p maxTime fuel c1)
                    have ho1' : o1 ∈ support (ramRunWithin (spec := specAnsAt W ansB) w RAMMacros.none p maxTime (fuel + 1) c) := by
                      rw [ramRunWithin_succ, mem_support_bind_iff]
                      refine ⟨.next c1, ?_, ho1⟩
                      unfold ramStepWithin
                      simp only [hp, ramInstrPreCost,
                        show c.time + (1 + wordsFor w (c.data.regs len)) ≤ maxTime by omega,
                        ↓reduceIte, mem_support_bind_iff]
                      exact ⟨.next c1, hs1, by simp [ht]⟩
                    obtain ⟨out1, c_end, rfl, hqEnd, _⟩ := hSup' o1 ho1'
                    have hm := ramRunWithin_queries_mono ho1
                    omega
                  · simp [ht] at hs2; exact absurd hs2 hst0_nf
                refine ⟨hqPlus, ?_, trivial⟩
                have hcu := Finset.card_union_le c.touched
                  (Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)))
                simp only [Nat.card_Ico, Nat.add_sub_cancel_left] at hcu
                omega
            | _ => trivial
      refine ⟨htime, hq, hcard, trivial, hqPre, ?_⟩
      intro st hst
      have hst' : st ∈ support (ramStepWithin (spec := specAnsAt W ansB) w RAMMacros.none maxTime p c) := by
        unfold supportAnsAt at hst
        rwa [simulateQ_restrictAnsAt_ramStepWithin] at hst
      have hm := ramStepWithin_mono_touched hst'
      cases st with
      | fault =>
          have hnone : none ∈ support (ramRunWithin (spec := specAnsAt W ansB) w RAMMacros.none p maxTime (fuel + 1) c) := by
            rw [ramRunWithin_succ, mem_support_bind_iff]
            exact ⟨.fault, hst', by simp⟩
          obtain ⟨_, _, hEq, _, _⟩ := hSup' none hnone
          cases hEq
      | halt out c' =>
          have hmem : some (out, c') ∈ support (ramRunWithin (spec := specAnsAt W ansB) w RAMMacros.none p maxTime (fuel + 1) c) := by
            rw [ramRunWithin_succ, mem_support_bind_iff]
            exact ⟨.halt out c', hst', by simp⟩
          obtain ⟨_, _, hEq, hq', hpost'⟩ := hSup' (some (out, c')) hmem
          injection hEq with hPair
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
          exact ⟨hm.2.1, hq', by omega, trivial, hpost'⟩
      | next c' =>
          apply ramRunHaltsAt_of_ramRunWithin hNE (by omega)
          intro o ho
          apply hSup' o
          rw [ramRunWithin_succ, mem_support_bind_iff]
          refine ⟨.next c', hst', ?_⟩
          unfold supportAnsAt at ho
          rwa [simulateQ_restrictAnsAt_ramRunWithin] at ho

/-! ## 2. Native Macro-Free Glue Blocks -/

/-- Single deterministic non-control instruction step for straight-line native blocks. -/
private def straightStep {r : Nat} (w : Nat) (c : RAMCfg r) : RAMInstr r → Option (RAMCfg r)
  | .const d v => if Fits w v then some (adv c (c.data.set d v) c.touched) else none
  | .copy d s => some (adv c (c.data.set d (c.data.regs s)) c.touched)
  | .bin f d i j =>
      let v := f.eval (c.data.regs i) (c.data.regs j)
      if Fits w v then some (adv c (c.data.set d v) c.touched) else none
  | .load d a =>
      some (adv c (c.data.set d (c.data.mem (c.data.regs a))) (insert (c.data.regs a) c.touched))
  | .store a s =>
      some (adv c ⟨c.data.regs, Function.update c.data.mem (c.data.regs a) (c.data.regs s)⟩
        (insert (c.data.regs a) c.touched))
  | _ => none

/-- Sequential straight-line evaluator for straight-line native blocks. -/
private def straightExec {r : Nat} (w : Nat) : List (RAMInstr r) → RAMCfg r → Option (RAMCfg r)
  | [], c => some c
  | ins :: rest, c => (straightStep w c ins).bind (straightExec w rest)

private theorem straightStep_blockSpec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w o : Nat} {M : RAMMacros} {p : RAMProgram r} {ins : RAMInstr r}
    {c0 c1 : RAMCfg r} (hp : p[o]? = some ins) (hStep : straightStep w c0 ins = some c1)
    (hpc : c0.pc = o) :
    BlockSpec (spec := spec) w M p o 1 (fun c => c = c0) (fun _ c' => c' = c1) 1
      (fun _ => pure (some c1)) := by
  have hDet : ∀ (next : RAMCfg r → RAMCfg r), c1 = next c0 →
      (c1.pc = o + 1 ∧ c1.time = c0.time + 1) →
      ramStep (spec := spec) w M p c0 = pure (.next c1) →
      BlockSpec (spec := spec) w M p o 1 (fun c => c = c0) (fun _ c' => c' = c1) 1
        (fun _ => pure (some c1)) := by
    intro next _ ⟨hpc1, ht1⟩ hstep
    exact CodeSpec.ofStepDet (fun _ => c1)
      (by rintro c ⟨hc, rfl⟩; exact ⟨by omega, by omega⟩)
      le_rfl
      (by rintro c ⟨_, rfl⟩; exact hstep)
      (by rintro c ⟨_, rfl⟩; refine ⟨by omega, by omega, ?_⟩; simp [InR]; omega)
      |>.mono (fun _ h => h)
        (by rintro c c' ⟨_, rfl⟩ rfl; exact ⟨hpc1, rfl⟩) le_rfl
  cases ins with
  | const d v =>
      simp only [straightStep] at hStep
      split at hStep
      · rename_i hFit
        injection hStep with hEq; subst hEq
        exact hDet (fun c => adv c (c.data.set d v) c.touched) rfl
          ⟨by simp [hpc], by simp⟩ (by simp [ramStep, hpc, hp, hFit, adv])
      · cases hStep
  | copy d s =>
      simp only [straightStep] at hStep; injection hStep with hEq; subst hEq
      exact hDet (fun c => adv c (c.data.set d (c.data.regs s)) c.touched) rfl
        ⟨by simp [hpc], by simp⟩ (by simp [ramStep, hpc, hp, adv])
  | bin f d i j =>
      simp only [straightStep] at hStep
      split at hStep
      · rename_i hFit
        injection hStep with hEq; subst hEq
        exact hDet (fun c => adv c (c.data.set d (f.eval (c.data.regs i) (c.data.regs j))) c.touched) rfl
          ⟨by simp [hpc], by simp⟩ (by simp [ramStep, hpc, hp, hFit, adv])
      · cases hStep
  | load d a =>
      simp only [straightStep] at hStep; injection hStep with hEq; subst hEq
      exact hDet (fun c => adv c (c.data.set d (c.data.mem (c.data.regs a))) (insert (c.data.regs a) c.touched)) rfl
        ⟨by simp [hpc], by simp⟩ (by simp [ramStep, hpc, hp, adv])
  | store a s =>
      simp only [straightStep] at hStep; injection hStep with hEq; subst hEq
      exact hDet (fun c => adv c ⟨c.data.regs, Function.update c.data.mem (c.data.regs a) (c.data.regs s)⟩
          (insert (c.data.regs a) c.touched)) rfl
        ⟨by simp [hpc], by simp⟩ (by simp [ramStep, hpc, hp, adv])
  | jump _ | branch _ _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
      simp [straightStep] at hStep

private theorem straightStep_pc {r w : Nat} {c0 c1 : RAMCfg r} {ins : RAMInstr r}
    (h : straightStep w c0 ins = some c1) : c1.pc = c0.pc + 1 := by
  cases ins with
  | const d v => simp only [straightStep] at h; split at h <;> simp at h; subst h; simp
  | copy d s => simp only [straightStep] at h; simp at h; subst h; simp
  | bin f d i j => simp only [straightStep] at h; split at h <;> simp at h; subst h; simp
  | load d a => simp only [straightStep] at h; simp at h; subst h; simp
  | store a s => simp only [straightStep] at h; simp at h; subst h; simp
  | jump _ | branch _ _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
      simp [straightStep] at h

private theorem straightExec_blockSpec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : Nat} {M : RAMMacros} {p : RAMProgram r} :
    ∀ (o : Nat) (blk : List (RAMInstr r)) (c0 c1 : RAMCfg r),
      BlockAt p o blk → c0.pc = o → straightExec w blk c0 = some c1 →
      BlockSpec (spec := spec) w M p o blk.length (fun c => c = c0) (fun _ c' => c' = c1)
        blk.length (fun _ => pure (some c1))
  | o, [], c0, c1, _, hpc, hExec => by
      simp only [straightExec, Option.some.injEq] at hExec
      subst hExec
      refine ((CodeSpec.skip (spec := spec) (w := w) (M := M) (p := p) (lo := o) (hi := o + 0)
        (Pre := fun c => c.pc = o ∧ c = c0) (by rintro c ⟨_, _⟩; simp [InR])).mono
        (fun _ h => h) (by rintro c c' ⟨hc, rfl⟩ rfl; exact ⟨by omega, rfl⟩) le_rfl).congr_f
        (by rintro c ⟨_, rfl⟩; rfl)
  | o, ins :: rest, c0, c2, hBlk, hpc, hExec => by
      simp only [straightExec] at hExec
      cases h1 : straightStep w c0 ins with
      | none => simp [h1] at hExec
      | some c1 =>
          simp only [h1, Option.bind_some] at hExec
          have hpc1 : c1.pc = o + 1 := by rw [straightStep_pc h1, hpc]
          have hp0 : p[o]? = some ins := by
            have := hBlk.get (i := 0) (by simp)
            simpa using this
          have hBlkRest : BlockAt p (o + 1) rest := by
            have hr := (show BlockAt p o ([ins] ++ rest) from hBlk).right
            simpa using hr
          have hA := straightStep_blockSpec (spec := spec) (w := w) (M := M) hp0 h1 hpc
          have hB := straightExec_blockSpec (spec := spec) (w := w) (M := M)
            (o + 1) rest c1 c2 hBlkRest hpc1 hExec
          have hSeq := BlockSpec.seq hA hB (by rintro _ _ _ rfl _ rfl; rfl)
          have hRes : BlockSpec (spec := spec) w M p o (1 + rest.length)
              (fun c => c = c0) (fun _ c' => c' = c2) (1 + rest.length)
              (fun _ => pure (some c2)) :=
            (hSeq.mono (fun _ h => h)
              (by rintro _ c' _ ⟨hpc', _, rfl, rfl⟩; exact ⟨hpc', rfl⟩) le_rfl).congr_f
              (by rintro _ _; simp [obind_pure_some])
          simpa [Nat.add_comm, List.length_cons] using hRes

/-- Helper to bound `ramInstrBits` for instructions using only registers `< 16`, constants `< 2^192`,
and targets `< 2^64`. -/
private theorem ramInstrBits_le_420 {r : Nat} (ins : RAMInstr r)
    (h : match ins with
      | .const d v => d.val < 16 ∧ v < 2 ^ 192
      | .copy d s => d.val < 16 ∧ s.val < 16
      | .bin _ d i j => d.val < 16 ∧ i.val < 16 ∧ j.val < 16
      | .load d a => d.val < 16 ∧ a.val < 16
      | .store a s => a.val < 16 ∧ s.val < 16
      | .jump t => t < 2 ^ 64
      | .branch (.eq i j) t => i.val < 16 ∧ j.val < 16 ∧ t < 2 ^ 64
      | .branch (.lt i j) t => i.val < 16 ∧ j.val < 16 ∧ t < 2 ^ 64
      | .halt p l => p.val < 16 ∧ l.val < 16
      | _ => False) :
    ramInstrBits ins ≤ 420 := by
  cases ins with
  | const d v =>
      have h1 := natFieldBits_le_10_of_lt_16 h.1
      have h2 := natFieldBits_le_of_lt_pow h.2
      simp only [ramInstrBits]; omega
  | copy d s =>
      have h1 := natFieldBits_le_10_of_lt_16 h.1
      have h2 := natFieldBits_le_10_of_lt_16 h.2
      simp only [ramInstrBits]; omega
  | bin f d i j =>
      have h1 := natFieldBits_le_10_of_lt_16 h.1
      have h2 := natFieldBits_le_10_of_lt_16 h.2.1
      have h3 := natFieldBits_le_10_of_lt_16 h.2.2
      simp only [ramInstrBits]; omega
  | load d a =>
      have h1 := natFieldBits_le_10_of_lt_16 h.1
      have h2 := natFieldBits_le_10_of_lt_16 h.2
      simp only [ramInstrBits]; omega
  | store a s =>
      have h1 := natFieldBits_le_10_of_lt_16 h.1
      have h2 := natFieldBits_le_10_of_lt_16 h.2
      simp only [ramInstrBits]; omega
  | jump t =>
      have h1 := natFieldBits_le_of_lt_pow h
      simp only [ramInstrBits]; omega
  | branch cnd t =>
      cases cnd with
      | eq i j =>
          have h1 := natFieldBits_le_10_of_lt_16 h.1
          have h2 := natFieldBits_le_10_of_lt_16 h.2.1
          have h3 := natFieldBits_le_of_lt_pow h.2.2
          simp only [ramInstrBits]; omega
      | lt i j =>
          have h1 := natFieldBits_le_10_of_lt_16 h.1
          have h2 := natFieldBits_le_10_of_lt_16 h.2.1
          have h3 := natFieldBits_le_of_lt_pow h.2.2
          simp only [ramInstrBits]; omega
  | halt p l =>
      have h1 := natFieldBits_le_10_of_lt_16 h.1
      have h2 := natFieldBits_le_10_of_lt_16 h.2
      simp only [ramInstrBits]; omega
  | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ => exact False.elim h

/-- Memory zeroing helper: zeroes `mem[dst .. dst + len - 1]`. -/
@[expose] def zeroRangeMem (m : Nat → Nat) (dst len : Nat) : Nat → Nat :=
  fun a => if dst ≤ a ∧ a < dst + len then 0 else m a

/-- Macro-free native loop zeroing `mem[r6 .. r6 + r8 - 1]` using scratch `r9..r12`.
Preserves `r0..r8, r13..r15` and all adversary registers `≥ 16`. Length `8`. -/
@[expose] def zeroRangeProg {r : Nat} (hr : 16 ≤ r) (o : Nat) : RAMProgram r :=
  let r6 := vmReg hr 6 (by omega);  let r8 := vmReg hr 8 (by omega)
  let r9 := vmReg hr 9 (by omega);  let r10 := vmReg hr 10 (by omega)
  let r11 := vmReg hr 11 (by omega); let r12 := vmReg hr 12 (by omega)
  [ .const r9 0
  , .const r10 1
  , .const r11 0
  , .branch (.eq r11 r8) (o + 8)
  , .bin .add r12 r6 r11
  , .store r12 r9
  , .bin .add r11 r11 r10
  , .jump (o + 3) ]

theorem zeroRangeProg_length {r : Nat} (hr : 16 ≤ r) (o : Nat) :
    (zeroRangeProg hr o).length = 8 := rfl

theorem zeroRangeProg_macroFree {r : Nat} (hr : 16 ≤ r) (o : Nat) :
    MacroFree (zeroRangeProg hr o) := by
  intro ins hins
  simp only [zeroRangeProg, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (intro _ _ _ _ _; simp)

theorem zeroRangeProg_instrBits {r : Nat} (hr : 16 ≤ r) {o : Nat} (ho : o + 8 < 2 ^ 64) :
    ∀ ins ∈ zeroRangeProg hr o, ramInstrBits ins ≤ 420 := by
  intro ins hins
  simp only [zeroRangeProg, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ramInstrBits_le_420 _ (by simp [vmReg]; first | done | omega)

private def zeroLoopIter {r : Nat} (hr : 16 ≤ r) (o : Nat) : Nat → RAMCfg r → RAMCfg r
  | 0, c => goto c (o + 8)
  | k + 1, c =>
      let r6 := vmReg hr 6 (by omega)
      let r9 := vmReg hr 9 (by omega)
      let r10 := vmReg hr 10 (by omega)
      let r11 := vmReg hr 11 (by omega)
      let r12 := vmReg hr 12 (by omega)
      let c1 := goto c (o + 4)
      let addr := c1.data.regs r6 + c1.data.regs r11
      let c2 := adv c1 (c1.data.set r12 addr) c1.touched
      let c3 := adv c2 ⟨c2.data.regs, Function.update c2.data.mem addr (c2.data.regs r9)⟩
        (insert addr c2.touched)
      let c4 := adv c3 (c3.data.set r11 (c3.data.regs r11 + c3.data.regs r10)) c3.touched
      zeroLoopIter hr o k (goto c4 (o + 3))

/-- Exact deterministic `BlockSpec` for `zeroRangeProg`: zeroes `[dst, dst + len)` in `5 * len + 4`
steps while preserving `r0..r8, r13..r15` and all registers `≥ 16`. -/
theorem zeroRangeProg_spec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : Nat} (hr : 16 ≤ r) {w : Nat} (hw : 2 ≤ w) {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} (hBlk : BlockAt p o (zeroRangeProg hr o))
    (m0 : Nat → Nat) (regs0 : Fin r → Nat) (dst len : Nat)
    (hFit : Fits w (dst + len)) :
    ∃ g : RAMCfg r → RAMCfg r, BlockSpec (spec := spec) w M p o 8
      (fun c => c.data.mem = m0 ∧ c.data.regs = regs0 ∧
        regs0 (vmReg hr 6 (by omega)) = dst ∧ regs0 (vmReg hr 8 (by omega)) = len)
      (fun c c' => c' = g c ∧ c'.data.mem = zeroRangeMem m0 dst len ∧
        c'.queries = c.queries ∧
        (∀ i : Fin r, (i.val < 9 ∨ 13 ≤ i.val) → c'.data.regs i = regs0 i))
      (5 * len + 4) (fun c => pure (some (g c))) := by
  let r6 := vmReg hr 6 (by omega);  let r8 := vmReg hr 8 (by omega)
  let r9 := vmReg hr 9 (by omega);  let r10 := vmReg hr 10 (by omega)
  let r11 := vmReg hr 11 (by omega); let r12 := vmReg hr 12 (by omega)
  have hFits0 : Fits w 0 := by
    unfold Fits; exact Nat.pos_of_ne_zero (by positivity)
  have hFits1 : Fits w 1 := by
    unfold Fits
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
    omega
  have hp0 : p[o]? = some (.const r9 0) := by simpa [zeroRangeProg] using hBlk.get (i := 0) (by simp [zeroRangeProg])
  have hp1 : p[o + 1]? = some (.const r10 1) := by simpa [zeroRangeProg] using hBlk.get (i := 1) (by simp [zeroRangeProg])
  have hp2 : p[o + 2]? = some (.const r11 0) := by simpa [zeroRangeProg] using hBlk.get (i := 2) (by simp [zeroRangeProg])
  have hp3 : p[o + 3]? = some (.branch (.eq r11 r8) (o + 8)) := by simpa [zeroRangeProg] using hBlk.get (i := 3) (by simp [zeroRangeProg])
  have hp4 : p[o + 4]? = some (.bin .add r12 r6 r11) := by simpa [zeroRangeProg] using hBlk.get (i := 4) (by simp [zeroRangeProg])
  have hp5 : p[o + 5]? = some (.store r12 r9) := by simpa [zeroRangeProg] using hBlk.get (i := 5) (by simp [zeroRangeProg])
  have hp6 : p[o + 6]? = some (.bin .add r11 r11 r10) := by simpa [zeroRangeProg] using hBlk.get (i := 6) (by simp [zeroRangeProg])
  have hp7 : p[o + 7]? = some (.jump (o + 3)) := by simpa [zeroRangeProg] using hBlk.get (i := 7) (by simp [zeroRangeProg])
  let stepBody : RAMCfg r → RAMCfg r := fun c =>
    let addr := c.data.regs r6 + c.data.regs r11
    let c2 := adv c (c.data.set r12 addr) c.touched
    let c3 := adv c2 ⟨c2.data.regs, Function.update c2.data.mem addr (c2.data.regs r9)⟩
      (insert addr c2.touched)
    adv c3 (c3.data.set r11 (c3.data.regs r11 + c3.data.regs r10)) c3.touched
  let initSetup : RAMCfg r → RAMCfg r := fun c =>
    let c1 := adv c (c.data.set r9 0) c.touched
    let c2 := adv c1 (c1.data.set r10 1) c1.touched
    adv c2 (c2.data.set r11 0) c2.touched
  refine ⟨fun c => zeroLoopIter hr o len (initSetup c), ?_⟩
  let Inv : Nat → RAMCfg r → Prop := fun k c =>
    k ≤ len ∧
    c.data.regs r6 = dst ∧ c.data.regs r8 = len ∧
    c.data.regs r9 = 0 ∧ c.data.regs r10 = 1 ∧ c.data.regs r11 = len - k ∧
    c.data.mem = zeroRangeMem m0 dst (len - k) ∧
    (∀ i : Fin r, (i.val < 9 ∨ 13 ≤ i.val) → c.data.regs i = regs0 i)
  have hBody : ∀ k, BlockSpec (spec := spec) w M p (o + 4) 3 (Inv (k + 1)) (fun _ c' => Inv k c') 3
      (fun c => pure (some (stepBody c))) := by
    intro k
    have hBlkBody : BlockAt p (o + 4) [.bin .add r12 r6 r11, .store r12 r9, .bin .add r11 r11 r10] := by
      intro i hi
      match i with
      | 0 => simpa using hp4
      | 1 => simpa [Nat.add_assoc] using hp5
      | 2 => simpa [Nat.add_assoc] using hp6
    have hstep : ∀ c, c.pc = o + 4 → Inv (k + 1) c →
        straightExec w [.bin .add r12 r6 r11, .store r12 r9, .bin .add r11 r11 r10] c =
          some (stepBody c) ∧ Inv k (stepBody c) := by
      intro c hpc hInv
      rcases hInv with ⟨hk, hr6, hr8, hr9, hr10, hr11, hmem, hregs⟩
      have hne_i : ∀ (j : Fin r), (j.val < 9 ∨ 13 ≤ j.val) → j ≠ r11 ∧ j ≠ r12 := by
        intro j hj; constructor <;> (intro h; have := congrArg Fin.val h; simp [r11, r12, vmReg] at this; omega)
      have hFit1 : Fits w (c.data.regs r6 + c.data.regs r11) := by
        rw [hr6, hr11]; unfold Fits at hFit ⊢; omega
      have hFit2 : Fits w (c.data.regs r11 + c.data.regs r10) := by
        rw [hr11, hr10]; unfold Fits at hFit ⊢; omega
      have hne11_12 : r11 ≠ r12 := by intro h; have := congrArg Fin.val h; simp [r11, r12, vmReg] at this
      have hne10_12 : r10 ≠ r12 := by intro h; have := congrArg Fin.val h; simp [r10, r12, vmReg] at this
      have hne9_12 : r9 ≠ r12 := by intro h; have := congrArg Fin.val h; simp [r9, r12, vmReg] at this
      have hne9_11 : r9 ≠ r11 := by intro h; have := congrArg Fin.val h; simp [r9, r11, vmReg] at this
      have hne10_11 : r10 ≠ r11 := by intro h; have := congrArg Fin.val h; simp [r10, r11, vmReg] at this
      constructor
      · simp [straightExec, straightStep, stepBody, adv, RAMData.set, RAMBinOp.eval,
          Function.update_of_ne hne11_12, Function.update_of_ne hne10_12, hFit1, hFit2]
      · refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [stepBody, adv, RAMData.set, Function.update_of_ne (hne_i r6 (by simp [r6, vmReg])).1,
            Function.update_of_ne (hne_i r6 (by simp [r6, vmReg])).2, hr6]
        · simp [stepBody, adv, RAMData.set, Function.update_of_ne (hne_i r8 (by simp [r8, vmReg])).1,
            Function.update_of_ne (hne_i r8 (by simp [r8, vmReg])).2, hr8]
        · simp [stepBody, adv, RAMData.set, Function.update_of_ne hne9_11, Function.update_of_ne hne9_12, hr9]
        · simp [stepBody, adv, RAMData.set, Function.update_of_ne hne10_11, Function.update_of_ne hne10_12, hr10]
        · simp [stepBody, adv, RAMData.set, Function.update_self,
            Function.update_of_ne hne11_12, Function.update_of_ne hne10_12, hr11, hr10]; omega
        · funext a
          simp only [stepBody, adv, RAMData.set, Function.update_of_ne hne9_12, hr6, hr9, hr11, hmem]
          by_cases ha : a = dst + (len - (k + 1))
          · subst ha
            simp [zeroRangeMem, show dst ≤ dst + (len - (k + 1)) ∧ dst + (len - (k + 1)) < dst + (len - k) by omega]
          · rw [Function.update_of_ne ha]
            by_cases h1 : dst ≤ a ∧ a < dst + (len - (k + 1))
            · simp [zeroRangeMem, h1, show dst ≤ a ∧ a < dst + (len - k) by omega]
            · simp [zeroRangeMem, h1, show ¬ (dst ≤ a ∧ a < dst + (len - k)) by omega]
        · intro i hi
          have ⟨h1, h2⟩ := hne_i i hi
          simp [stepBody, adv, RAMData.set, Function.update_of_ne h1, Function.update_of_ne h2, hregs i hi]
    refine ⟨?_, ?_⟩
    · intro c ⟨hpc, hInv⟩ T hT
      have ⟨hExec, _⟩ := hstep c hpc hInv
      exact (straightExec_blockSpec (spec := spec) (w := w) (M := M) (o + 4) _ c (stepBody c)
        hBlkBody hpc hExec).run c ⟨hpc, rfl⟩ T hT
    · intro c ⟨hpc, hInv⟩ c' hc'
      have ⟨hExec, hInv'⟩ := hstep c hpc hInv
      have hp := (straightExec_blockSpec (spec := spec) (w := w) (M := M) (o + 4) _ c (stepBody c)
        hBlkBody hpc hExec).post c ⟨hpc, rfl⟩ c' hc'
      rcases hp with ⟨⟨hpc', rfl⟩, ht⟩
      exact ⟨⟨hpc', hInv'⟩, ht⟩
  have hLoop := loop_spec (spec := spec) (w := w) (M := M) (p := p) (o := o + 3) (lb := 3) (tB := 3)
    (.eq r11 r8) Inv (by simpa using hp3) (by simpa using hp7)
    (fun k c pc' h => h)
    (fun c _ h => by simp [condHolds, h.2.2.1, h.2.2.2.2.2.1])
    (fun k c _ h => by simp [condHolds, h.2.2.1, h.2.2.2.2.2.1]; omega)
    hBody len
  have hLoopEq : ∀ k c, loopModel (spec := spec) (o + 3) (o + 8) (fun c => pure (some (stepBody c))) k c =
      pure (some (zeroLoopIter hr o k c)) := by
    intro k
    induction k with
    | zero => intro c; rfl
    | succ k ih =>
        intro c
        simp only [loopModel, obind_pure_some, ih, zeroLoopIter, stepBody, r6, r9, r10, r11, r12]
  have hLoopQ : ∀ k c, (zeroLoopIter hr o k c).queries = c.queries := by
    intro k; induction k with
    | zero => intro c; rfl
    | succ k ih => intro c; simp only [zeroLoopIter, ih, goto, adv]
  have hBlkInit : BlockAt p o [.const r9 0, .const r10 1, .const r11 0] := by
    intro i hi
    match i with
    | 0 => simpa using hp0
    | 1 => simpa [Nat.add_assoc] using hp1
    | 2 => simpa [Nat.add_assoc] using hp2
  have h012 : BlockSpec (spec := spec) w M p o 3
      (fun c => c.data.mem = m0 ∧ c.data.regs = regs0 ∧ regs0 r6 = dst ∧ regs0 r8 = len)
      (fun c c' => c' = initSetup c) 3 (fun c => pure (some (initSetup c))) := by
    have hExecInit : ∀ c : RAMCfg r,
        straightExec w [.const r9 0, .const r10 1, .const r11 0] c = some (initSetup c) := by
      intro c; simp [straightExec, straightStep, initSetup, adv, RAMData.set, hFits0, hFits1]
    refine ⟨?_, ?_⟩
    · intro c ⟨hpc, _⟩ T hT
      exact (straightExec_blockSpec (spec := spec) (w := w) (M := M) o _ c (initSetup c)
        hBlkInit hpc (hExecInit c)).run c ⟨hpc, rfl⟩ T hT
    · intro c ⟨hpc, _⟩ c' hc'
      exact (straightExec_blockSpec (spec := spec) (w := w) (M := M) o _ c (initSetup c)
        hBlkInit hpc (hExecInit c)).post c ⟨hpc, rfl⟩ c' hc'
  have hLoop' : BlockSpec (spec := spec) w M p (o + 3) 5 (Inv len)
      (fun c c' => c' = zeroLoopIter hr o len c ∧ Inv 0 c') (5 * len + 1)
      (fun c => pure (some (zeroLoopIter hr o len c))) := by
    refine ⟨?_, ?_⟩
    · intro c hc T hT
      have hr := hLoop.run c hc T (by omega)
      rw [hr]
      simpa [show o + 3 + 3 + 2 = o + 8 by omega] using hLoopEq len c
    · intro c hc c' hc'
      have hp := hLoop.post c hc c' (by
        have heq := hLoopEq len c
        simpa [show o + 3 + 3 + 2 = o + 8 by omega, heq] using hc')
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
      subst hc'
      exact ⟨⟨by simpa [show o + 3 + 3 + 2 = o + 8 by omega] using hp.1.1, rfl, hp.1.2⟩, by omega⟩
  have hAll := BlockSpec.seq h012 hLoop' (by
    rintro c c' _ ⟨hm, hr_, hr6, hr8⟩ _ rfl
    have hne : ∀ (j : Fin r), (j.val < 9 ∨ 13 ≤ j.val) → j ≠ r9 ∧ j ≠ r10 ∧ j ≠ r11 := by
      intro j hj; refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; simp [r9, r10, r11, vmReg] at this; omega)
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have ⟨a, b, d⟩ := hne r6 (by simp [r6, vmReg])
      simp [initSetup, adv, RAMData.set, Function.update_of_ne a, Function.update_of_ne b, Function.update_of_ne d, hr_, hr6]
    · have ⟨a, b, d⟩ := hne r8 (by simp [r8, vmReg])
      simp [initSetup, adv, RAMData.set, Function.update_of_ne a, Function.update_of_ne b, Function.update_of_ne d, hr_, hr8]
    · simp [initSetup, adv, RAMData.set,
        Function.update_of_ne (show r9 ≠ r11 by intro h; have := congrArg Fin.val h; simp [r9, r11, vmReg] at this),
        Function.update_of_ne (show r9 ≠ r10 by intro h; have := congrArg Fin.val h; simp [r9, r10, vmReg] at this)]
    · simp [initSetup, adv, RAMData.set,
        Function.update_of_ne (show r10 ≠ r11 by intro h; have := congrArg Fin.val h; simp [r10, r11, vmReg] at this)]
    · simp [initSetup, adv, RAMData.set]
    · funext a; simp [initSetup, adv, RAMData.set, hm, zeroRangeMem]
    · intro i hi; have ⟨a, b, d⟩ := hne i hi
      simp [initSetup, adv, RAMData.set, Function.update_of_ne a, Function.update_of_ne b, Function.update_of_ne d, hr_])
  refine (hAll.mono (fun c ⟨hpc, hpre⟩ => ⟨hpc, hpre⟩) ?_ (by omega)).congr_f
    (by rintro c _; simp [obind_pure_some])
  rintro c c' ⟨_, hm, hr_, hr6, hr8⟩ ⟨hpc', _, rfl, rfl, hInv0⟩
  refine ⟨hpc', rfl, ?_, ?_, hInv0.2.2.2.2.2.2.2⟩
  · simpa [Nat.sub_zero] using hInv0.2.2.2.2.2.2.1
  · rw [hLoopQ]; rfl

/-- Initial mathematical `VMState` after `vmBootLoader ++ initInputCopy1` on input bit-string `bs`. -/
@[expose] def stage1InitVMState (w entryFnId fp₀ hp₀ : Nat) (bs : List Bool) : VMState :=
  let ws := packBits w bs
  let mem1 := writeWords (fun _ => 0) hp₀ ws
  let mem2 := Function.update (Function.update mem1 (fp₀ + 1) hp₀) (fp₀ + 2) bs.length
  { curFn := entryFnId
    pc := 0
    fp := fp₀
    hp := hp₀ + ws.length
    mem := mem2
    callStack := []
    bank0 := fun _ => 0
    advSite := 0
    qPtr := 0
    qLen := 0
    outPtr := 0
    outLen := 0
    steps := 0
    bulkWords := 0
    queries := 0 }

/-- Stage-1 entry prelude placed immediately after `vmBootLoader`: copies `ramLoad` input from
`mem[1..nw]` into `vmBase + layout.frameBase + hp₀`, zeroes Bank 0 `[0..nw]`, and sets
`curFn := entryFnId`, `fp := fp₀`, `hp := hp₀ + nw`, `reg 1 := hp₀`, `reg 2 := len`. Length `44`. -/
@[expose] def initInputCopy1 {r : Nat} (hr : 16 ≤ r) (w vmBase : Nat) (layout : VMLayout)
    (entryFnId fp₀ hp₀ o : Nat) : RAMProgram r :=
  let r0 := vmReg hr 0 (by omega);  let r1 := vmReg hr 1 (by omega)
  let r2 := vmReg hr 2 (by omega);  let r3 := vmReg hr 3 (by omega)
  let r6 := vmReg hr 6 (by omega);  let r7 := vmReg hr 7 (by omega)
  let r8 := vmReg hr 8 (by omega)
  [ .const r0 0
  , .load r1 r0
  , .const r2 (w - 1)
  , .bin .add r8 r1 r2
  , .const r2 w
  , .bin .div r8 r8 r2
  , .copy r3 r8
  , .const r6 (vmBase + layout.frameBase + hp₀)
  , .const r7 1 ] ++
  copyFwdProg hr (o + 9) ++
  [ .const r6 0
  , .const r2 1
  , .bin .add r8 r3 r2 ] ++
  zeroRangeProg hr (o + 21) ++
  [ .const r0 (vmBase + 0)
  , .const r2 entryFnId
  , .store r0 r2
  , .const r0 (vmBase + 2)
  , .const r2 fp₀
  , .store r0 r2
  , .const r0 (vmBase + 3)
  , .const r2 hp₀
  , .bin .add r2 r2 r3
  , .store r0 r2
  , .const r0 (vmBase + layout.frameBase + fp₀ + 1)
  , .const r2 hp₀
  , .store r0 r2
  , .const r0 (vmBase + layout.frameBase + fp₀ + 2)
  , .store r0 r1 ]

theorem initInputCopy1_length {r : Nat} (hr : 16 ≤ r) (w vmBase : Nat) (layout : VMLayout)
    (entryFnId fp₀ hp₀ o : Nat) :
    (initInputCopy1 hr w vmBase layout entryFnId fp₀ hp₀ o).length = 44 := by
  simp [initInputCopy1, copyFwdProg_length, zeroRangeProg_length]

theorem initInputCopy1_macroFree {r : Nat} (hr : 16 ≤ r) (w vmBase : Nat) (layout : VMLayout)
    (entryFnId fp₀ hp₀ o : Nat) :
    MacroFree (initInputCopy1 hr w vmBase layout entryFnId fp₀ hp₀ o) := by
  unfold initInputCopy1
  refine macroFree_append (macroFree_append (macroFree_append (macroFree_append ?_ ?_) ?_) ?_) ?_
  · intro ins h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (intro _ _ _ _ _; simp)
  · exact copyFwdProg_macroFree hr (o + 9)
  · intro ins h; simp at h; rcases h with rfl | rfl | rfl <;> (intro _ _ _ _ _; simp)
  · exact zeroRangeProg_macroFree hr (o + 21)
  · intro ins h; simp at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (intro _ _ _ _ _; simp)

theorem initInputCopy1_instrBits {r : Nat} (hr : 16 ≤ r) {w vmBase : Nat} {layout : VMLayout}
    {entryFnId fp₀ hp₀ o : Nat}
    (hw : w < 2 ^ 192) (hEntry : entryFnId < 2 ^ 192)
    (hFrame : vmBase + layout.frameBase + hp₀ < 2 ^ 192) (hLayout16 : 16 ≤ layout.frameBase)
    (hFp : fp₀ + 2 ≤ hp₀) (ho : o + 44 < 2 ^ 64) :
    ∀ ins ∈ initInputCopy1 hr w vmBase layout entryFnId fp₀ hp₀ o, ramInstrBits ins ≤ 420 := by
  intro ins hins
  simp only [initInputCopy1, List.mem_append] at hins
  rcases hins with (((h1 | h2) | h3) | h4) | h5
  · simp at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ramInstrBits_le_420 _ (by simp [vmReg]; first | done | omega)
  · exact le_trans (copyFwdProg_instrBits hr (by omega) ins h2) (by omega)
  · simp at h3
    rcases h3 with rfl | rfl | rfl
    all_goals exact ramInstrBits_le_420 _ (by simp [vmReg])
  · exact zeroRangeProg_instrBits hr (by omega) ins h4
  · simp at h5
    rcases h5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ramInstrBits_le_420 _ (by simp [vmReg]; first | done | omega)

/-- Yield-return glue block placed at `vmHandlerPC`: copies Bank-0 yield control slots
`vmBase + 4..8` back into the VM frame `r0..r4` (zeroing `outLen` and, on halt `site = 0`,
zeroing `outPtr` and optionally clamping `qLen := hLen`), then jumps to `loopPC`. -/
@[expose] def vmYieldReturnBlock {r : Nat} (hr : 16 ≤ r) (vmBase loopPC : Nat)
    (clampHaltLen? : Option Nat) (o : Nat) : RAMProgram r :=
  let r0 := vmReg hr 0 (by omega);  let r1 := vmReg hr 1 (by omega)
  let r2 := vmReg hr 2 (by omega);  let r3 := vmReg hr 3 (by omega)
  let r4 := vmReg hr 4 (by omega);  let r5 := vmReg hr 5 (by omega)
  let r6 := vmReg hr 6 (by omega);  let r7 := vmReg hr 7 (by omega)
  let thenBlk : RAMProgram r := match clampHaltLen? with
    | none => [.const r5 0, .store r3 r6]
    | some hLen => [.const r5 0, .store r3 r6, .const r7 hLen,
        .const r3 (vmBase + 6), .store r3 r7, .store r2 r7]
  [ .const r0 vmBase
  , .const r1 1
  , .const r2 (vmBase + 13)
  , .load r2 r2
  , .bin .add r2 r0 r2
  , .const r3 (vmBase + 2)
  , .load r3 r3
  , .bin .add r2 r2 r3
  , .const r3 (vmBase + 4)
  , .load r4 r3
  , .store r2 r4
  , .bin .add r2 r2 r1
  , .const r3 (vmBase + 5)
  , .load r5 r3
  , .store r2 r5
  , .bin .add r2 r2 r1
  , .const r3 (vmBase + 6)
  , .load r5 r3
  , .store r2 r5
  , .const r6 0
  , .const r3 (vmBase + 8)
  , .store r3 r6
  , .const r3 (vmBase + 7)
  , .load r5 r3
  , .branch (.eq r4 r6) (o + 26)
  , .jump (o + 26 + thenBlk.length) ] ++
  thenBlk ++
  [ .bin .add r2 r2 r1
  , .store r2 r5
  , .bin .add r2 r2 r1
  , .store r2 r6
  , .jump loopPC ]

theorem vmYieldReturnBlock_length {r : Nat} (hr : 16 ≤ r) (vmBase loopPC : Nat)
    (clampHaltLen? : Option Nat) (o : Nat) :
    (vmYieldReturnBlock hr vmBase loopPC clampHaltLen? o).length =
      match clampHaltLen? with | none => 33 | some _ => 37 := by
  cases clampHaltLen? <;> rfl

theorem vmYieldReturnBlock_macroFree {r : Nat} (hr : 16 ≤ r) (vmBase loopPC : Nat)
    (clampHaltLen? : Option Nat) (o : Nat) :
    MacroFree (vmYieldReturnBlock hr vmBase loopPC clampHaltLen? o) := by
  cases clampHaltLen? with
  | none =>
      intro ins h; simp [vmYieldReturnBlock] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (intro _ _ _ _ _; simp)
  | some hLen =>
      intro ins h; simp [vmYieldReturnBlock] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (intro _ _ _ _ _; simp)

theorem vmYieldReturnBlock_instrBits {r : Nat} (hr : 16 ≤ r) {vmBase loopPC : Nat}
    {clampHaltLen? : Option Nat} {o : Nat}
    (hVm : vmBase + 13 < 2 ^ 192) (hLoop : loopPC < 2 ^ 64) (ho : o + 37 < 2 ^ 64)
    (hClamp : match clampHaltLen? with | none => True | some hLen => hLen < 2 ^ 192) :
    ∀ ins ∈ vmYieldReturnBlock hr vmBase loopPC clampHaltLen? o, ramInstrBits ins ≤ 420 := by
  cases clampHaltLen? with
  | none =>
      intro ins h; simp [vmYieldReturnBlock] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact ramInstrBits_le_420 _ (by simp [vmReg]; first | done | omega)
  | some hLen =>
      intro ins h; simp [vmYieldReturnBlock] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact ramInstrBits_le_420 _ (by simp [vmReg]; first | done | omega)

/-- Stage-1 pause-halt block for `TargetRAMWithin2`: copies Bank 0 `[0 .. backupLen)` into the
backup slot `[vmBase + 16 .. vmBase + 16 + backupLen)` before executing native `RAMInstr.halt r1 r2`.
Length `13`. -/
@[expose] def vmPauseHaltBlock {r : Nat} (hr : 16 ≤ r) (vmBase backupLen o : Nat) : RAMProgram r :=
  let r1 := vmReg hr 1 (by omega);  let r2 := vmReg hr 2 (by omega)
  let r6 := vmReg hr 6 (by omega);  let r7 := vmReg hr 7 (by omega)
  let r8 := vmReg hr 8 (by omega)
  [ .const r6 (vmBase + 16), .const r7 0, .const r8 backupLen ] ++
  copyFwdProg hr (o + 3) ++
  [ .halt r1 r2 ]

theorem vmPauseHaltBlock_length {r : Nat} (hr : 16 ≤ r) (vmBase backupLen o : Nat) :
    (vmPauseHaltBlock hr vmBase backupLen o).length = 13 := by
  simp [vmPauseHaltBlock, copyFwdProg_length]

theorem vmPauseHaltBlock_macroFree {r : Nat} (hr : 16 ≤ r) (vmBase backupLen o : Nat) :
    MacroFree (vmPauseHaltBlock hr vmBase backupLen o) := by
  unfold vmPauseHaltBlock
  refine macroFree_append (macroFree_append ?_ (copyFwdProg_macroFree hr (o + 3))) ?_
  · intro ins h; simp at h; rcases h with rfl | rfl | rfl <;> (intro _ _ _ _ _; simp)
  · intro ins h; simp at h; subst h; intro _ _ _ _ _; simp

theorem vmPauseHaltBlock_instrBits {r : Nat} (hr : 16 ≤ r) {vmBase backupLen o : Nat}
    (hVm : vmBase + 16 < 2 ^ 192) (hBk : backupLen < 2 ^ 192) (ho : o + 13 < 2 ^ 64) :
    ∀ ins ∈ vmPauseHaltBlock hr vmBase backupLen o, ramInstrBits ins ≤ 420 := by
  intro ins h
  simp only [vmPauseHaltBlock, List.mem_append] at h
  rcases h with (h1 | h2) | h3
  · simp at h1; rcases h1 with rfl | rfl | rfl
    all_goals exact ramInstrBits_le_420 _ (by simp [vmReg]; first | done | omega)
  · exact le_trans (copyFwdProg_instrBits hr (by omega) ins h2) (by omega)
  · simp at h3; subst h3; exact ramInstrBits_le_420 _ (by simp [vmReg])

/-- Stage-2 entry `VMState` produced by `stage2Prelude` from a paused Stage-1 state `stP` and
Stage-2 input bit-string `bs₂`. -/
@[expose] def mkStage2VMState (w fn2Id fp₀ : Nat) (stP : VMState) (bs₂ : List Bool) : VMState :=
  let ws₂ := packBits w bs₂
  let mem1 := writeWords stP.mem stP.hp ws₂
  let mem2 := Function.update (Function.update mem1 (fp₀ + 1) stP.hp) (fp₀ + 2) bs₂.length
  { stP with
    curFn := fn2Id
    pc := 0
    fp := fp₀
    hp := stP.hp + ws₂.length
    callStack := []
    mem := mem2
    queries := 0 }

/-- Stage-2 entry prelude placed at `pc = 0` in `linkedProgram2Stage2`: copies Stage-2 `ramLoad`
input onto the live VM heap at `stP.hp`, restores Bank 0 `[0 .. backupLen)` from
`[vmBase + 16 .. vmBase + 16 + backupLen)`, and updates `(curFn, pc, fp, hp, csp, r1, r2)`
without re-running `vmBootLoader`. Length `52`. -/
@[expose] def stage2Prelude {r : Nat} (hr : 16 ≤ r) (w vmBase : Nat) (layout : VMLayout)
    (fn2Id fp₀ backupLen o : Nat) : RAMProgram r :=
  let r0 := vmReg hr 0 (by omega);  let r1 := vmReg hr 1 (by omega)
  let r2 := vmReg hr 2 (by omega);  let r3 := vmReg hr 3 (by omega)
  let r4 := vmReg hr 4 (by omega);  let r5 := vmReg hr 5 (by omega)
  let r6 := vmReg hr 6 (by omega);  let r7 := vmReg hr 7 (by omega)
  let r8 := vmReg hr 8 (by omega)
  [ .const r0 0
  , .load r1 r0
  , .const r2 (w - 1)
  , .bin .add r8 r1 r2
  , .const r2 w
  , .bin .div r8 r8 r2
  , .const r0 (vmBase + 3)
  , .load r3 r0
  , .const r4 (vmBase + layout.frameBase)
  , .bin .add r6 r4 r3
  , .const r7 1 ] ++
  copyFwdProg hr (o + 11) ++
  [ .copy r5 r8
  , .const r6 0
  , .const r7 (vmBase + 16)
  , .const r8 backupLen ] ++
  copyFwdProg hr (o + 24) ++
  [ .const r0 (vmBase + 0)
  , .const r2 fn2Id
  , .store r0 r2
  , .const r0 (vmBase + 1)
  , .const r2 0
  , .store r0 r2
  , .const r0 (vmBase + 2)
  , .const r2 fp₀
  , .store r0 r2
  , .const r0 (vmBase + 3)
  , .bin .add r2 r3 r5
  , .store r0 r2
  , .const r0 (vmBase + 9)
  , .const r2 0
  , .store r0 r2
  , .const r0 (vmBase + layout.frameBase + fp₀ + 1)
  , .store r0 r3
  , .const r0 (vmBase + layout.frameBase + fp₀ + 2)
  , .store r0 r1 ]

theorem stage2Prelude_length {r : Nat} (hr : 16 ≤ r) (w vmBase : Nat) (layout : VMLayout)
    (fn2Id fp₀ backupLen o : Nat) :
    (stage2Prelude hr w vmBase layout fn2Id fp₀ backupLen o).length = 52 := by
  simp [stage2Prelude, copyFwdProg_length]

theorem stage2Prelude_macroFree {r : Nat} (hr : 16 ≤ r) (w vmBase : Nat) (layout : VMLayout)
    (fn2Id fp₀ backupLen o : Nat) :
    MacroFree (stage2Prelude hr w vmBase layout fn2Id fp₀ backupLen o) := by
  unfold stage2Prelude
  refine macroFree_append (macroFree_append (macroFree_append (macroFree_append ?_ ?_) ?_) ?_) ?_
  · intro ins h; simp at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (intro _ _ _ _ _; simp)
  · exact copyFwdProg_macroFree hr (o + 11)
  · intro ins h; simp at h; rcases h with rfl | rfl | rfl | rfl <;> (intro _ _ _ _ _; simp)
  · exact copyFwdProg_macroFree hr (o + 24)
  · intro ins h; simp at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (intro _ _ _ _ _; simp)

theorem stage2Prelude_instrBits {r : Nat} (hr : 16 ≤ r) {w vmBase : Nat} {layout : VMLayout}
    {fn2Id fp₀ backupLen o : Nat}
    (hw : w < 2 ^ 192) (hFn2 : fn2Id < 2 ^ 192) (hBk : backupLen < 2 ^ 192)
    (hFrame : vmBase + layout.frameBase + fp₀ + 2 < 2 ^ 192) (hLayout16 : 16 ≤ layout.frameBase)
    (ho : o + 52 < 2 ^ 64) :
    ∀ ins ∈ stage2Prelude hr w vmBase layout fn2Id fp₀ backupLen o, ramInstrBits ins ≤ 420 := by
  intro ins h
  simp only [stage2Prelude, List.mem_append] at h
  rcases h with (((h1 | h2) | h3) | h4) | h5
  · simp at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ramInstrBits_le_420 _ (by simp [vmReg]; first | done | omega)
  · exact le_trans (copyFwdProg_instrBits hr (by omega) ins h2) (by omega)
  · simp at h3; rcases h3 with rfl | rfl | rfl | rfl
    all_goals exact ramInstrBits_le_420 _ (by simp [vmReg]; first | done | omega)
  · exact le_trans (copyFwdProg_instrBits hr (by omega) ins h4) (by omega)
  · simp at h5
    rcases h5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ramInstrBits_le_420 _ (by simp [vmReg]; first | done | omega)

/-! ### Block Specs for `initInputCopy1`, `vmYieldReturnBlock`, `vmPauseHaltBlock`, `stage2Prelude` -/

private theorem update_fin_lt16 {r : Nat} {f : Fin r → Nat} {j i : Fin r} {v : Nat}
    (hj : j.val < 16) (hi : 16 ≤ i.val) :
    Function.update f j v i = f i := by
  rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega)]

private theorem fits_le {w a b : Nat} (h : a ≤ b) (hb : Fits w b) : Fits w a :=
  Nat.lt_of_le_of_lt h hb

private theorem writeWords_get_in (m : Nat → Nat) (a : Nat) (ws : List Nat) {i : Nat}
    (hi : i < ws.length) : writeWords m a ws (a + i) = ws[i] := by
  simp [writeWords, List.getD, hi]

private theorem writeWords_get_out (m : Nat → Nat) (a : Nat) (ws : List Nat) {x : Nat}
    (hout : x < a ∨ a + ws.length ≤ x) : writeWords m a ws x = m x := by
  simp [writeWords, show ¬ (a ≤ x ∧ x < a + ws.length) by omega]

private theorem wordsFor_eq_div {w n : Nat} (hw : 0 < w) :
    wordsFor w n = (n + (w - 1)) / w := by
  unfold wordsFor
  have hne : w ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  congr 1; omega

/-- Exact deterministic `BlockSpec` for `initInputCopy1`: establishes `VMStateRel` at
`stage1InitVMState` with zeroed Bank 0 and preserved adversary registers `≥ 16`. -/
private theorem initInputCopy1_vmStateRel {r : Nat}
    {w vmBase : Nat} {layout : VMLayout} {prog : VMProg}
    (entryFnId fp₀ hp₀ : Nat) (bs : List Bool)
    (hWF : layout.WellFormed prog)
    (hFrame16 : 16 ≤ layout.frameBase)
    (hWsLen : (packBits w bs).length = wordsFor w bs.length)
    (hInSmall : wordsFor w bs.length + 1 ≤ vmBase)
    {c0 c2 c4 c5 : RAMCfg r} (hQ0 : c0.queries = 0) (hq5 : c5.queries = c0.queries)
    (hRel0 : VMStateRel vmBase layout prog
      (initVMState hp₀ (writeWords (fun _ => 0) 0 (bs.length :: packBits w bs)) c0.queries vmBase layout.frameBase) c0)
    (hPost2_mem : c2.data.mem = memCopyRange c0.data.mem c0.data.mem (vmBase + layout.frameBase + hp₀) 1 (wordsFor w bs.length))
    (hPost4_mem : c4.data.mem = zeroRangeMem c2.data.mem 0 (wordsFor w bs.length + 1))
    (hmem5 : c5.data.mem = Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update c4.data.mem (vmBase + 0) entryFnId)
            (vmBase + 2) fp₀)
          (vmBase + 3) (hp₀ + wordsFor w bs.length))
        (vmBase + layout.frameBase + fp₀ + 1) hp₀)
      (vmBase + layout.frameBase + fp₀ + 2) bs.length) :
    VMStateRel vmBase layout prog (stage1InitVMState w entryFnId fp₀ hp₀ bs) c5 := by
  set nw := wordsFor w bs.length
  have hMemAbove : ∀ a, vmBase ≤ a → c4.data.mem a = c2.data.mem a := by
    intro a ha; rw [hPost4_mem]
    simp [zeroRangeMem, show ¬ (a < nw + 1) by clear * - ha hInSmall; omega]
  have hMemLowVm : ∀ a, vmBase ≤ a → a < vmBase + layout.frameBase → c4.data.mem a = c0.data.mem a := by
    intro a ha1 ha2
    rw [hMemAbove a ha1, hPost2_mem]
    simp [memCopyRange, show ¬ (vmBase + layout.frameBase + hp₀ ≤ a ∧ a < vmBase + layout.frameBase + hp₀ + nw) by
      clear * - ha2; omega]
  have hLowOther : ∀ a, vmBase ≤ a → a < vmBase + layout.frameBase →
      a ≠ vmBase + 0 → a ≠ vmBase + 2 → a ≠ vmBase + 3 → c5.data.mem a = c0.data.mem a := by
    intro a ha1 ha2 hne0 hne2 hne3
    rw [hmem5]; simp only [Function.update_apply]
    split_ifs <;> try omega
    exact hMemLowVm a ha1 ha2
  have hLowSlot : ∀ k, k < 14 → k ≠ 0 → k ≠ 2 → k ≠ 3 → c5.data.mem (vmBase + k) = c0.data.mem (vmBase + k) :=
    fun k hk h0 h2 h3 => hLowOther (vmBase + k) (Nat.le_add_right _ _)
      (by clear * - hFrame16 hk; omega) (by clear * - h0; omega) (by clear * - h2; omega) (by clear * - h3; omega)
  refine
    { curFn := by
        rw [hmem5]; simp only [stage1InitVMState, Function.update_apply]
        split_ifs <;> first | rfl | omega
      pc := by rw [hLowSlot 1 (by decide) (by decide) (by decide) (by decide), hRel0.pc]; rfl
      fp := by
        rw [hmem5]; simp only [stage1InitVMState, Function.update_apply]
        split_ifs <;> first | rfl | omega
      hp := by
        rw [hmem5]; simp only [stage1InitVMState, Function.update_apply, hWsLen]
        split_ifs <;> first | rfl | omega
      advSite := by rw [hLowSlot 4 (by decide) (by decide) (by decide) (by decide), hRel0.advSite]; rfl
      qPtr := by rw [hLowSlot 5 (by decide) (by decide) (by decide) (by decide), hRel0.qPtr]; rfl
      qLen := by rw [hLowSlot 6 (by decide) (by decide) (by decide) (by decide), hRel0.qLen]; rfl
      outPtr := by rw [hLowSlot 7 (by decide) (by decide) (by decide) (by decide), hRel0.outPtr]; rfl
      outLen := by rw [hLowSlot 8 (by decide) (by decide) (by decide) (by decide), hRel0.outLen]; rfl
      csp := by rw [hLowSlot 9 (by decide) (by decide) (by decide) (by decide), hRel0.csp]; rfl
      fnTableSlot := by rw [hLowSlot 10 (by decide) (by decide) (by decide) (by decide), hRel0.fnTableSlot]
      codeSlot := by rw [hLowSlot 11 (by decide) (by decide) (by decide) (by decide), hRel0.codeSlot]
      callStackSlot := by rw [hLowSlot 12 (by decide) (by decide) (by decide) (by decide), hRel0.callStackSlot]
      frameSlot := by rw [hLowSlot 13 (by decide) (by decide) (by decide) (by decide), hRel0.frameSlot]
      progLoaded := by
        refine programLoaded_congr hWF hRel0.progLoaded fun a ha1 ha2 => ?_
        have h16 := hWF.fnTable_ge; have hfr := hWF.frame_ge
        exact hLowOther a (by clear * - ha1; omega) (by clear * - ha2 hfr; omega)
          (by clear * - ha1 h16; omega) (by clear * - ha1 h16; omega) (by clear * - ha1 h16; omega)
      stackLoaded := by simp [stage1InitVMState, InterpreterBulk.CallStackLoaded]
      dataMem := fun a => by
        rw [hmem5]; simp only [stage1InitVMState]
        by_cases ha2 : a = fp₀ + 2
        · subst ha2; simp [show vmBase + layout.frameBase + (fp₀ + 2) = vmBase + layout.frameBase + fp₀ + 2 by clear * -; omega]
        · rw [Function.update_of_ne (by clear * - ha2; omega), Function.update_of_ne ha2]
          by_cases ha1 : a = fp₀ + 1
          · subst ha1; simp [show vmBase + layout.frameBase + (fp₀ + 1) = vmBase + layout.frameBase + fp₀ + 1 by clear * -; omega]
          · rw [Function.update_of_ne (by clear * - ha1; omega), Function.update_of_ne ha1]
            simp only [
              Function.update_of_ne (show vmBase + layout.frameBase + a ≠ vmBase + 3 by clear * - hFrame16; omega),
              Function.update_of_ne (show vmBase + layout.frameBase + a ≠ vmBase + 2 by clear * - hFrame16; omega),
              Function.update_of_ne (show vmBase + layout.frameBase + a ≠ vmBase + 0 by clear * - hFrame16; omega)]
            rw [hMemAbove _ (by clear * -; omega), hPost2_mem]
            unfold memCopyRange
            by_cases hin : hp₀ ≤ a ∧ a < hp₀ + nw
            · have hcond : vmBase + layout.frameBase + hp₀ ≤ vmBase + layout.frameBase + a ∧
                  vmBase + layout.frameBase + a < vmBase + layout.frameBase + hp₀ + nw := by clear * - hin; omega
              simp only [hcond, and_self, ↓reduceIte]
              have hidx : 1 + (vmBase + layout.frameBase + a - (vmBase + layout.frameBase + hp₀)) =
                  0 + (1 + (a - hp₀)) := by clear * - hin; omega
              rw [hidx, hRel0.bank0Mem _ (by clear * - hin hInSmall; omega)]; dsimp only [initVMState]
              have hget1 := writeWords_get_in (fun _ => 0) 0 (bs.length :: packBits w bs)
                (i := 1 + (a - hp₀)) (by simp [hWsLen]; clear * - hin; omega)
              rw [hget1]
              have hget2 := writeWords_get_in (fun _ => 0) hp₀ (packBits w bs)
                (i := a - hp₀) (by rw [hWsLen]; clear * - hin; omega)
              rw [show hp₀ + (a - hp₀) = a by clear * - hin; omega] at hget2
              rw [hget2]; simp [Nat.add_comm]
            · have hcond : ¬ (vmBase + layout.frameBase + hp₀ ≤ vmBase + layout.frameBase + a ∧
                  vmBase + layout.frameBase + a < vmBase + layout.frameBase + hp₀ + nw) := by clear * - hin; omega
              simp only [hcond, ↓reduceIte]
              rw [hRel0.dataMem a]; dsimp only [initVMState]
              have h0 := writeWords_get_out (fun _ => 0) 0 (bs.length :: packBits w bs)
                (x := vmBase + layout.frameBase + a) (by simp [hWsLen]; clear * - hInSmall; omega)
              have h1 := writeWords_get_out (fun _ => 0) hp₀ (packBits w bs)
                (x := a) (by rw [hWsLen]; clear * - hin; omega)
              rw [h0, h1]
      bank0Mem := fun a ha => by
        rw [hmem5]; simp only [stage1InitVMState, Function.update_apply]
        split_ifs <;> try omega
        rw [hPost4_mem]; unfold zeroRangeMem
        by_cases hlt : a < nw + 1
        · simp [hlt]
        · simp only [show ¬ (0 ≤ a ∧ a < 0 + (nw + 1)) by clear * - hlt; omega, ↓reduceIte]
          rw [hPost2_mem]; unfold memCopyRange
          simp only [show ¬ (vmBase + layout.frameBase + hp₀ ≤ a ∧ a < vmBase + layout.frameBase + hp₀ + nw) by
            clear * - ha; omega, ↓reduceIte]
          rw [hRel0.bank0Mem a ha]; dsimp only [initVMState]
          exact writeWords_get_out (fun _ => 0) 0 (bs.length :: packBits w bs) (by simp [hWsLen]; clear * - hlt; omega)
      queriesEq := by rw [hq5, hQ0]; rfl }

theorem initInputCopy1_spec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : Nat} (hr : 16 ≤ r) {w vmBase : Nat} (hw64 : 64 ≤ w) {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} {layout : VMLayout} {prog : VMProg}
    (entryFnId fp₀ hp₀ : Nat) (bs : List Bool)
    (hWF : layout.WellFormed prog)
    (hBlk : BlockAt p o (initInputCopy1 hr w vmBase layout entryFnId fp₀ hp₀ o))
    (hFitEntry : Fits w entryFnId)
    (hFitFrameHP : Fits w (vmBase + layout.frameBase + hp₀ + wordsFor w bs.length))
    (hFpLt : fp₀ + 2 < hp₀)
    (hInSmall : wordsFor w bs.length + 1 ≤ vmBase)
    (hFitLen : Fits w (bs.length + (w - 1)))
    (c0 : RAMCfg r) (hpc0 : c0.pc = o) (hQ0 : c0.queries = 0)
    (hRel0 : VMStateRel vmBase layout prog
      (initVMState hp₀ (writeWords (fun _ => 0) 0 (bs.length :: packBits w bs)) c0.queries vmBase layout.frameBase) c0) :
    ∃ cEnd : RAMCfg r, BlockSpec (spec := spec) w M p o 44
      (fun c => c = c0)
      (fun _ c' => c' = cEnd ∧
        VMStateRel vmBase layout prog (stage1InitVMState w entryFnId fp₀ hp₀ bs) c' ∧
        c'.queries = c0.queries ∧
        (∀ i : Fin r, 16 ≤ i.val → c'.data.regs i = c0.data.regs i))
      (12 * wordsFor w bs.length + 39) (fun _ => pure (some cEnd)) := by
  have hwPos : 0 < w := by clear * - hw64; omega
  have hw2 : 2 ≤ w := by clear * - hw64; omega
  let nw := wordsFor w bs.length
  have hWsLen : (packBits w bs).length = nw := packBits_length hwPos bs
  have hFrame16 : 16 ≤ layout.frameBase := by
    have h1 := hWF.fnTable_ge; have h2 := hWF.code_ge; have h3 := hWF.callStack_ge; have h4 := hWF.frame_ge
    clear * - h1 h2 h3 h4; omega
  have hFitsW : Fits w w := by unfold Fits; have h := Nat.lt_two_pow_self (n := w); clear * - h; omega
  have hFits0 : Fits w 0 := fits_le (Nat.zero_le _) hFitsW
  have hFits1 : Fits w 1 := fits_le (by clear * - hw64; omega) hFitsW
  have hFitsW1 : Fits w (w - 1) := fits_le (Nat.sub_le _ _) hFitsW
  have hFitsDiv : Fits w ((bs.length + (w - 1)) / w) :=
    fits_le (Nat.div_le_self _ _) hFitLen
  have hDivEq : (bs.length + (w - 1)) / w = nw := (wordsFor_eq_div hwPos).symm
  have hFitsDst : Fits w (vmBase + layout.frameBase + hp₀) := fits_le (Nat.le_add_right _ _) hFitFrameHP
  have hMem0 : c0.data.mem 0 = bs.length := by
    rw [hRel0.bank0Mem 0 (by clear * - hInSmall; omega)]
    exact writeWords_get_in (fun _ => 0) 0 (bs.length :: packBits w bs) (i := 0) (by simp)
  let r0 := vmReg hr 0 (by decide); let r1 := vmReg hr 1 (by decide)
  let r2 := vmReg hr 2 (by decide); let r3 := vmReg hr 3 (by decide)
  let r6 := vmReg hr 6 (by decide); let r7 := vmReg hr 7 (by decide)
  let r8 := vmReg hr 8 (by decide)
  let blk1 : RAMProgram r :=
    [ .const r0 0, .load r1 r0,
      .const r2 (w - 1), .bin .add r8 r1 r2,
      .const r2 w, .bin .div r8 r8 r2,
      .copy r3 r8,
      .const r6 (vmBase + layout.frameBase + hp₀),
      .const r7 1 ]
  let blk3 : RAMProgram r :=
    [ .const r6 0, .const r2 1,
      .bin .add r8 r3 r2 ]
  let blk5 : RAMProgram r :=
    [ .const r0 (vmBase + 0), .const r2 entryFnId, .store r0 r2,
      .const r0 (vmBase + 2), .const r2 fp₀, .store r0 r2,
      .const r0 (vmBase + 3), .const r2 hp₀, .bin .add r2 r2 r3, .store r0 r2,
      .const r0 (vmBase + layout.frameBase + fp₀ + 1), .const r2 hp₀, .store r0 r2,
      .const r0 (vmBase + layout.frameBase + fp₀ + 2), .store r0 r1 ]
  have hBlk1 : BlockAt p o blk1 := hBlk.left.left.left.left
  have hBlkCopy : BlockAt p (o + 9) (copyFwdProg hr (o + 9)) := by
    have h := hBlk.left.left.left.right
    simpa [List.length_cons, List.length_nil] using h
  have hBlk3 : BlockAt p (o + 18) blk3 := by
    have h := hBlk.left.left.right
    simp only [List.length_append, copyFwdProg_length, List.length_cons, List.length_nil] at h
    simpa [blk3, Nat.add_assoc] using h
  have hBlkZero : BlockAt p (o + 21) (zeroRangeProg hr (o + 21)) := by
    have h := hBlk.left.right
    simp only [List.length_append, copyFwdProg_length, List.length_cons, List.length_nil] at h
    simpa [Nat.add_assoc] using h
  have hBlk5 : BlockAt p (o + 29) blk5 := by
    have h := hBlk.right
    simp only [List.length_append, copyFwdProg_length, zeroRangeProg_length,
      List.length_cons, List.length_nil] at h
    simpa [blk5, Nat.add_assoc] using h
  -- Step 1: straight-line prefix (9 insns)
  have hExec1 : ∃ c1, straightExec w blk1 c0 = some c1 ∧
      c1.pc = o + 9 ∧ c1.data.mem = c0.data.mem ∧ c1.queries = c0.queries ∧
      c1.data.regs r1 = bs.length ∧ c1.data.regs r3 = nw ∧
      c1.data.regs r6 = vmBase + layout.frameBase + hp₀ ∧
      c1.data.regs r7 = 1 ∧ c1.data.regs r8 = nw ∧
      (∀ i : Fin r, 16 ≤ i.val → c1.data.regs i = c0.data.regs i) := by
    have hE : ∃ c1, straightExec w blk1 c0 = some c1 := by
      simp [blk1, straightExec, straightStep, adv, RAMData.set, RAMBinOp.eval,
        r0, r1, r2, r3, r6, r7, r8, vmReg, hFits0, hFitsW1, hFitsW, hFitsDst, hFits1,
        hMem0, hFitLen, hFitsDiv]
    obtain ⟨c1, hc1⟩ := hE
    have hEq : c1 = _ := Option.some.inj (by
      simpa [blk1, straightExec, straightStep, adv, RAMData.set, RAMBinOp.eval,
        Function.update_apply, r0, r1, r2, r3, r6, r7, r8, vmReg, hFits0, hFitsW1, hFitsW, hFitsDst, hFits1,
        hMem0, hFitLen, hFitsDiv] using hc1.symm)
    refine ⟨c1, hc1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEq]; simp [hpc0]
    · rw [hEq]
    · rw [hEq]
    · rw [hEq]; simp [r1, vmReg]
    · rw [hEq]; simp [r3, vmReg, hDivEq]
    · rw [hEq]; simp [r6, vmReg]
    · rw [hEq]; simp [r7, vmReg]
    · rw [hEq]; simp [r8, vmReg, hDivEq]
    · intro i hi; rw [hEq]; dsimp only
      repeat rw [update_fin_lt16 (by simp) hi]
  obtain ⟨c1, hE1, hpc1, hmem1, hq1, hr1_1, hr3_1, hr6_1, hr7_1, hr8_1, hregs1⟩ := hExec1
  have hS1 := straightExec_blockSpec (spec := spec) (w := w) (M := M) o blk1 c0 c1 hBlk1 hpc0 hE1
  -- Step 2: copyFwdProg (9 insns, 7*nw + 3 steps)
  obtain ⟨gCopy, hCopy⟩ := copyFwdProg_spec (spec := spec) hr hw2 (M := M) hBlkCopy
    c1.data.mem c1.data.regs (vmBase + layout.frameBase + hp₀) 1 nw
    hFitFrameHP (fits_le (by dsimp only [nw]; clear * - hInSmall; omega) hFitFrameHP) (Or.inr (by dsimp only [nw]; clear * - hInSmall; omega))
  let c2 := gCopy c1
  have hCopy' : BlockSpec (spec := spec) w M p (o + 9) 9
      (fun c => c = c1) (fun _ c' => c' = c2) (7 * nw + 3) (fun _ => pure (some c2)) := by
    refine (hCopy.mono
      (by rintro c ⟨hpc, rfl⟩; exact ⟨hpc, rfl, rfl, hr6_1, hr7_1, hr8_1⟩)
      (by rintro c c' ⟨_, rfl⟩ ⟨hpc', hEq, _⟩; exact ⟨hpc', hEq⟩) le_rfl).congr_f
      (by rintro c ⟨_, rfl⟩; rfl)
  have hS12 := blockSpec_seqDet (fA := fun _ => c1) (fB := fun _ => c2)
    (show BlockSpec (spec := spec) w M p o 9 (fun c => c = c0) (fun _ c' => c' = c1) 9
      (fun _ => pure (some c1)) from hS1) hCopy'
    (fun _ _ _ _ => rfl)
  have hPost2 : c2.pc = o + 18 ∧
      c2.data.mem = memCopyRange c0.data.mem c0.data.mem (vmBase + layout.frameBase + hp₀) 1 nw ∧
      c2.queries = c0.queries ∧
      c2.data.regs r1 = bs.length ∧ c2.data.regs r3 = nw ∧
      (∀ i : Fin r, 16 ≤ i.val → c2.data.regs i = c0.data.regs i) := by
    have hP := hCopy.post c1 ⟨hpc1, rfl, rfl, hr6_1, hr7_1, hr8_1⟩ c2 (by simp [c2])
    rcases hP.1 with ⟨hpc2, _, hmem2, hq2, hregs2⟩
    refine ⟨by clear * - hpc2; omega, hmem1 ▸ hmem2, hq1 ▸ hq2, ?_, ?_, ?_⟩
    · rw [hregs2 _ (Or.inl (by simp [r1, vmReg])), hr1_1]
    · rw [hregs2 _ (Or.inl (by simp [r3, vmReg])), hr3_1]
    · intro i hi; rw [hregs2 i (Or.inr (by clear * - hi; omega)), hregs1 i hi]
  -- Step 3: setup zeroRangeProg (3 insns)
  have hFitsNw1 : Fits w (nw + 1) := fits_le (by dsimp only [nw]; clear * - hInSmall; omega) hFitFrameHP
  have hExec3 : ∃ c3, straightExec w blk3 c2 = some c3 ∧
      c3.pc = o + 21 ∧ c3.data.mem = c2.data.mem ∧ c3.queries = c0.queries ∧
      c3.data.regs r1 = bs.length ∧ c3.data.regs r3 = nw ∧
      c3.data.regs r6 = 0 ∧ c3.data.regs r8 = nw + 1 ∧
      (∀ i : Fin r, 16 ≤ i.val → c3.data.regs i = c0.data.regs i) := by
    have hr1_2 := hPost2.2.2.2.1
    have hr3_2 := hPost2.2.2.2.2.1
    simp only [r1, r3, vmReg] at hr1_2 hr3_2
    have hE : ∃ c3, straightExec w blk3 c2 = some c3 := by
      simp [blk3, straightExec, straightStep, adv, RAMData.set, RAMBinOp.eval,
        r2, r3, r6, r8, vmReg, hFits0, hFits1, hr3_2, hFitsNw1]
    obtain ⟨c3, hc3⟩ := hE
    have hEq : c3 = _ := Option.some.inj (by
      simpa [blk3, straightExec, straightStep, adv, RAMData.set, RAMBinOp.eval,
        Function.update_apply, r2, r3, r6, r8, vmReg, hFits0, hFits1, hr3_2, hFitsNw1] using hc3.symm)
    refine ⟨c3, hc3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEq]; simp [hPost2.1]
    · rw [hEq]
    · rw [hEq]; exact hPost2.2.2.1
    · rw [hEq]; simp [r1, vmReg, hr1_2]
    · rw [hEq]; simp [r3, vmReg, hr3_2]
    · rw [hEq]; simp [r6, vmReg]
    · rw [hEq]; simp [r8, vmReg]
    · intro i hi; rw [hEq]; dsimp only
      repeat rw [update_fin_lt16 (by simp) hi]
      exact hPost2.2.2.2.2.2 i hi
  obtain ⟨c3, hE3, hpc3, hmem3, hq3, hr1_3, hr3_3, hr6_3, hr8_3, hregs3⟩ := hExec3
  have hS3 := straightExec_blockSpec (spec := spec) (w := w) (M := M) (o + 18) blk3 c2 c3 hBlk3 hPost2.1 hE3
  -- Step 4: zeroRangeProg (8 insns, 5*(nw+1) + 4 steps)
  obtain ⟨gZero, hZero⟩ := zeroRangeProg_spec (spec := spec) hr hw2 (M := M) hBlkZero
    c3.data.mem c3.data.regs 0 (nw + 1) (by simpa using hFitsNw1)
  let c4 := gZero c3
  have hPost4 : c4.pc = o + 29 ∧
      c4.data.mem = zeroRangeMem c2.data.mem 0 (nw + 1) ∧
      c4.queries = c0.queries ∧
      c4.data.regs r1 = bs.length ∧ c4.data.regs r3 = nw ∧
      (∀ i : Fin r, 16 ≤ i.val → c4.data.regs i = c0.data.regs i) := by
    have hP := hZero.post c3 ⟨hpc3, rfl, rfl, hr6_3, hr8_3⟩ c4 (by simp [c4])
    rcases hP.1 with ⟨hpc4, _, hmem4, hq4, hregs4⟩
    refine ⟨by clear * - hpc4; omega, hmem3 ▸ hmem4, hq3 ▸ hq4, ?_, ?_, ?_⟩
    · rw [hregs4 _ (Or.inl (by simp [r1, vmReg])), hr1_3]
    · rw [hregs4 _ (Or.inl (by simp [r3, vmReg])), hr3_3]
    · intro i hi; rw [hregs4 i (Or.inr (by clear * - hi; omega)), hregs3 i hi]
  -- Step 5: suffix storing control slots & entry regs (15 insns)
  have hFitsVm0 : Fits w vmBase := fits_le (by clear * -; omega) hFitFrameHP
  have hFitsVm2 : Fits w (vmBase + 2) := fits_le (by clear * - hFrame16; omega) hFitFrameHP
  have hFitsVm3 : Fits w (vmBase + 3) := fits_le (by clear * - hFrame16; omega) hFitFrameHP
  have hFitsFp0 : Fits w fp₀ := fits_le (by clear * - hFpLt; omega) hFitFrameHP
  have hFitsHp0 : Fits w hp₀ := fits_le (by clear * -; omega) hFitFrameHP
  have hFitsHp1 : Fits w (hp₀ + nw) := fits_le (by clear * -; omega) hFitFrameHP
  have hFitsR1Addr : Fits w (vmBase + layout.frameBase + fp₀ + 1) := fits_le (by clear * - hFpLt; omega) hFitFrameHP
  have hFitsR2Addr : Fits w (vmBase + layout.frameBase + fp₀ + 2) := fits_le (by clear * - hFpLt; omega) hFitFrameHP
  have hExec5 : ∃ c5, straightExec w blk5 c4 = some c5 ∧
      c5.pc = o + 44 ∧ c5.queries = c0.queries ∧
      c5.data.mem = Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update c4.data.mem (vmBase + 0) entryFnId)
              (vmBase + 2) fp₀)
            (vmBase + 3) (hp₀ + nw))
          (vmBase + layout.frameBase + fp₀ + 1) hp₀)
        (vmBase + layout.frameBase + fp₀ + 2) bs.length ∧
      (∀ i : Fin r, 16 ≤ i.val → c5.data.regs i = c0.data.regs i) := by
    have hr1_4 := hPost4.2.2.2.1
    have hr3_4 := hPost4.2.2.2.2.1
    simp only [r1, r3, vmReg] at hr1_4 hr3_4
    have hE : ∃ c5, straightExec w blk5 c4 = some c5 := by
      simp [blk5, straightExec, straightStep, adv, RAMData.set, RAMBinOp.eval,
        r0, r1, r2, r3, vmReg, hFitsVm0, hFitEntry, hFitsVm2, hFitsFp0, hFitsVm3,
        hFitsHp0, hFitsHp1, hFitsR1Addr, hFitsR2Addr, hr3_4]
    obtain ⟨c5, hc5⟩ := hE
    have hEq : c5 = _ := Option.some.inj (by
      simpa [blk5, straightExec, straightStep, adv, RAMData.set, RAMBinOp.eval,
        Function.update_apply, r0, r1, r2, r3, vmReg, hFitsVm0, hFitEntry, hFitsVm2, hFitsFp0, hFitsVm3,
        hFitsHp0, hFitsHp1, hFitsR1Addr, hFitsR2Addr, hr3_4] using hc5.symm)
    refine ⟨c5, hc5, ?_, ?_, ?_, ?_⟩
    · rw [hEq]; simp [hPost4.1]
    · rw [hEq]; exact hPost4.2.2.1
    · rw [hEq]; simp [hr1_4]
    · intro i hi; rw [hEq]; dsimp only
      repeat rw [update_fin_lt16 (by simp) hi]
      exact hPost4.2.2.2.2.2 i hi
  obtain ⟨c5, hE5, hpc5, hq5, hmem5, hregs5⟩ := hExec5
  have hS5 := straightExec_blockSpec (spec := spec) (w := w) (M := M) (o + 29) blk5 c4 c5 hBlk5 hPost4.1 hE5
  have hZero' : BlockSpec (spec := spec) w M p (o + 21) 8
      (fun c => c = c3) (fun _ c' => c' = c4) (5 * (nw + 1) + 4) (fun _ => pure (some c4)) := by
    refine (hZero.mono
      (by rintro c ⟨hpc, rfl⟩; exact ⟨hpc, rfl, rfl, hr6_3, hr8_3⟩)
      (by rintro c c' ⟨_, rfl⟩ ⟨hpc', hEq, _⟩; exact ⟨hpc', hEq⟩) le_rfl).congr_f
      (by rintro c ⟨_, rfl⟩; rfl)
  -- Chain all 5 BlockSpecs together
  have hS123 := blockSpec_seqDet (fA := fun _ => c2) (fB := fun _ => c3) hS12
    (show BlockSpec (spec := spec) w M p (o + (9 + 9)) 3 (fun c => c = c2) (fun _ c' => c' = c3) 3
      (fun _ => pure (some c3)) from by simpa [blk3, Nat.add_assoc] using hS3)
    (fun _ _ _ _ => rfl)
  have hS1234 := blockSpec_seqDet (fA := fun _ => c3) (fB := fun _ => c4) hS123
    (show BlockSpec (spec := spec) w M p (o + (9 + 9 + 3)) 8 (fun c => c = c3) (fun _ c' => c' = c4)
      (5 * (nw + 1) + 4) (fun _ => pure (some c4)) from by simpa [Nat.add_assoc] using hZero')
    (fun _ _ _ _ => rfl)
  have hS12345 := blockSpec_seqDet (fA := fun _ => c4) (fB := fun _ => c5) hS1234
    (show BlockSpec (spec := spec) w M p (o + (9 + 9 + 3 + 8)) 15 (fun c => c = c4) (fun _ c' => c' = c5) 15
      (fun _ => pure (some c5)) from by simpa [blk5, Nat.add_assoc] using hS5)
    (fun _ _ _ _ => rfl)
  have hRel5 := initInputCopy1_vmStateRel entryFnId fp₀ hp₀ bs hWF hFrame16 hWsLen hInSmall
    hQ0 hq5 hRel0 hPost2.2.1 hPost4.2.1 hmem5
  refine ⟨c5, hS12345.mono (fun _ h => h) ?_ (by dsimp only [nw]; clear * -; omega)⟩
  rintro _ c' ⟨_, rfl⟩ ⟨hpc', rfl⟩
  exact ⟨hpc', rfl, hRel5, hq5, hregs5⟩

/-- Helper: `unpackWords` shifted by `base` agrees whenever memory agrees at `base + i`. -/
private theorem unpackWords_congr_shift {w base ptr len : Nat} {m1 m2 : Nat → Nat}
    (h : ∀ i < wordsFor w len, m1 (base + ptr + i) = m2 (ptr + i)) :
    unpackWords w m1 (base + ptr) len = unpackWords w m2 ptr len := by
  unfold unpackWords
  congr 1
  apply List.flatMap_congr
  intro i hi
  rw [List.mem_range] at hi
  rw [h i hi]

/-- Exact deterministic simulation of `vmYieldReturnBlock`: copies yield slots `vmBase + 4..7`
into VM frame `r0..r3`, zeroes `vmBase + 8` and frame `r4` (and on `site = 0` zeroes `vmBase + 7`
& frame `r3`, optionally clamping `vmBase + 6` & frame `r2` to `hLen`), and jumps to `loopPC`
in `≤ 36` steps while preserving adversary registers `≥ 16`. -/
private theorem vmYieldReturn_vmStateRel {r : Nat}
    {vmBase : Nat} {layout : VMLayout} {prog : VMProg}
    (hWF : layout.WellFormed prog) (hFrame16 : 16 ≤ layout.frameBase)
    (stY : VMState) (site qPtr qLen outPtr : Nat) (b0' : Nat → Nat)
    (hStackCap : 3 * stY.callStack.length ≤ layout.frameBase - layout.callStackBase)
    (c0 cEnd : RAMCfg r)
    (hRel0 : VMStateRel vmBase layout prog
      { stY with advSite := site, qPtr := qPtr, qLen := qLen, outPtr := outPtr,
                 outLen := c0.data.mem (vmBase + 8), bank0 := b0' } c0)
    (qLen' outPtr' : Nat) (hqEnd : cEnd.queries = c0.queries)
    (hmEnd : ∀ a, cEnd.data.mem a =
      if a = vmBase + layout.frameBase + stY.fp + 4 then 0
      else if a = vmBase + layout.frameBase + stY.fp + 3 then outPtr'
      else if a = vmBase + layout.frameBase + stY.fp + 2 then qLen'
      else if a = vmBase + layout.frameBase + stY.fp + 1 then qPtr
      else if a = vmBase + layout.frameBase + stY.fp then site
      else if a = vmBase + 8 then 0
      else if a = vmBase + 7 then outPtr'
      else if a = vmBase + 6 then qLen'
      else c0.data.mem a) :
    VMStateRel vmBase layout prog (setYieldRegs stY site qPtr qLen' outPtr' 0 b0') cEnd := by
  set physFP := vmBase + layout.frameBase + stY.fp
  have hLowOther : ∀ a, vmBase ≤ a → a < vmBase + layout.frameBase →
      a ≠ vmBase + 6 → a ≠ vmBase + 7 → a ≠ vmBase + 8 → cEnd.data.mem a = c0.data.mem a := by
    intro a ha1 ha2 h6 h7 h8
    rw [hmEnd]
    simp only [
      show a ≠ physFP + 4 by clear * - physFP ha2; omega,
      show a ≠ physFP + 3 by clear * - physFP ha2; omega,
      show a ≠ physFP + 2 by clear * - physFP ha2; omega,
      show a ≠ physFP + 1 by clear * - physFP ha2; omega,
      show a ≠ physFP by clear * - physFP ha2; omega,
      h8, h7, h6, ↓reduceIte]
  have hLowSlot : ∀ k, k < 14 → k ≠ 6 → k ≠ 7 → k ≠ 8 → cEnd.data.mem (vmBase + k) = c0.data.mem (vmBase + k) :=
    fun k hk h6 h7 h8 => hLowOther (vmBase + k) (Nat.le_add_right _ _)
      (by clear * - physFP hFrame16 hk; omega) (by clear * - h6; omega) (by clear * - h7; omega) (by clear * - h8; omega)
  have hSlotNeFP : ∀ k d, k < 16 → vmBase + k ≠ physFP + d := fun k d hk => by
    clear * - physFP hFrame16 hk; omega
  refine
    { curFn := by rw [hLowSlot 0 (by decide) (by decide) (by decide) (by decide), hRel0.curFn]; rfl
      pc := by rw [hLowSlot 1 (by decide) (by decide) (by decide) (by decide), hRel0.pc]; rfl
      fp := by rw [hLowSlot 2 (by decide) (by decide) (by decide) (by decide), hRel0.fp]; rfl
      hp := by rw [hLowSlot 3 (by decide) (by decide) (by decide) (by decide), hRel0.hp]; rfl
      advSite := by rw [hLowSlot 4 (by decide) (by decide) (by decide) (by decide), hRel0.advSite]; rfl
      qPtr := by rw [hLowSlot 5 (by decide) (by decide) (by decide) (by decide), hRel0.qPtr]; rfl
      qLen := by
        rw [hmEnd]
        simp only [hSlotNeFP 6 4 (by decide), hSlotNeFP 6 3 (by decide), hSlotNeFP 6 2 (by decide),
          hSlotNeFP 6 1 (by decide), show vmBase + 6 ≠ physFP from by simpa using hSlotNeFP 6 0 (by decide),
          show vmBase + 6 ≠ vmBase + 8 by clear * -; omega,
          show vmBase + 6 ≠ vmBase + 7 by clear * -; omega, ↓reduceIte]; rfl
      outPtr := by
        rw [hmEnd]
        simp only [hSlotNeFP 7 4 (by decide), hSlotNeFP 7 3 (by decide), hSlotNeFP 7 2 (by decide),
          hSlotNeFP 7 1 (by decide), show vmBase + 7 ≠ physFP from by simpa using hSlotNeFP 7 0 (by decide),
          show vmBase + 7 ≠ vmBase + 8 by clear * -; omega, ↓reduceIte]; rfl
      outLen := by
        rw [hmEnd]
        simp only [hSlotNeFP 8 4 (by decide), hSlotNeFP 8 3 (by decide), hSlotNeFP 8 2 (by decide),
          hSlotNeFP 8 1 (by decide), show vmBase + 8 ≠ physFP from by simpa using hSlotNeFP 8 0 (by decide),
          ↓reduceIte]; rfl
      csp := by rw [hLowSlot 9 (by decide) (by decide) (by decide) (by decide), hRel0.csp]; rfl
      fnTableSlot := by rw [hLowSlot 10 (by decide) (by decide) (by decide) (by decide), hRel0.fnTableSlot]
      codeSlot := by rw [hLowSlot 11 (by decide) (by decide) (by decide) (by decide), hRel0.codeSlot]
      callStackSlot := by rw [hLowSlot 12 (by decide) (by decide) (by decide) (by decide), hRel0.callStackSlot]
      frameSlot := by rw [hLowSlot 13 (by decide) (by decide) (by decide) (by decide), hRel0.frameSlot]
      progLoaded := by
        refine programLoaded_congr hWF hRel0.progLoaded fun a ha1 ha2 => ?_
        have h16 := hWF.fnTable_ge; have hfr := hWF.frame_ge
        exact hLowOther a (by clear * - ha1; omega) (by clear * - ha2 hfr; omega)
          (by clear * - ha1 h16; omega) (by clear * - ha1 h16; omega) (by clear * - ha1 h16; omega)
      stackLoaded := by
        have hcs := hWF.callStack_ge; have hfr := hWF.frame_ge
        have hfn := hWF.fnTable_ge; have hcd := hWF.code_ge
        exact callStackLoaded_congr hRel0.stackLoaded fun a ha1 ha2 => by
          dsimp only [setYieldRegs, VMState.setReg] at ha2
          exact hLowOther a (by clear * - ha1; omega) (by clear * - ha2 hStackCap hfr; omega)
            (by clear * - ha1 hfn hcd hcs; omega) (by clear * - ha1 hfn hcd hcs; omega)
            (by clear * - ha1 hfn hcd hcs; omega)
      dataMem := fun a => by
        rw [hmEnd]; simp only [setYieldRegs, VMState.setReg]
        by_cases h4 : a = stY.fp + 4
        · subst h4; simp [physFP, Nat.add_assoc]
        · simp only [show vmBase + layout.frameBase + a ≠ physFP + 4 by clear * - physFP h4; omega,
            ↓reduceIte, Function.update_of_ne h4]
          by_cases h3 : a = stY.fp + 3
          · subst h3; simp [physFP, Nat.add_assoc]
          · simp only [show vmBase + layout.frameBase + a ≠ physFP + 3 by clear * - physFP h3; omega,
              ↓reduceIte, Function.update_of_ne h3]
            by_cases h2 : a = stY.fp + 2
            · subst h2; simp [physFP, Nat.add_assoc]
            · simp only [show vmBase + layout.frameBase + a ≠ physFP + 2 by clear * - physFP h2; omega,
                ↓reduceIte, Function.update_of_ne h2]
              by_cases h1 : a = stY.fp + 1
              · subst h1; simp [physFP, Nat.add_assoc]
              · simp only [show vmBase + layout.frameBase + a ≠ physFP + 1 by clear * - physFP h1; omega,
                  ↓reduceIte, Function.update_of_ne h1]
                by_cases h0 : a = stY.fp + 0
                · subst h0; simp [physFP]
                · simp only [show vmBase + layout.frameBase + a ≠ physFP by clear * - physFP h0; omega,
                    show vmBase + layout.frameBase + a ≠ vmBase + 8 by clear * - hFrame16; omega,
                    show vmBase + layout.frameBase + a ≠ vmBase + 7 by clear * - hFrame16; omega,
                    show vmBase + layout.frameBase + a ≠ vmBase + 6 by clear * - hFrame16; omega, ↓reduceIte,
                    Function.update_of_ne h0]
                  exact hRel0.dataMem a
      bank0Mem := fun a ha => by
        rw [hmEnd]
        simp only [
          show a ≠ physFP + 4 by clear * - physFP ha; omega,
          show a ≠ physFP + 3 by clear * - physFP ha; omega,
          show a ≠ physFP + 2 by clear * - physFP ha; omega,
          show a ≠ physFP + 1 by clear * - physFP ha; omega,
          show a ≠ physFP by clear * - physFP ha; omega,
          show a ≠ vmBase + 8 by clear * - physFP ha; omega,
          show a ≠ vmBase + 7 by clear * - physFP ha; omega,
          show a ≠ vmBase + 6 by clear * - physFP ha; omega, ↓reduceIte]
        exact hRel0.bank0Mem a ha
      queriesEq := by rw [hqEnd, hRel0.queriesEq]; rfl }

private theorem vmYieldReturn_mem_none {vmBase frameBase fp site qPtr qLen : Nat}
    (hFrame16 : 16 ≤ frameBase) (m0 : Nat → Nat) (hm6 : m0 (vmBase + 6) = qLen) (a : Nat) :
    let physFP := vmBase + frameBase + fp
    let mPre := Function.update (Function.update (Function.update (Function.update m0 physFP site)
      (physFP + 1) qPtr) (physFP + 2) qLen) (vmBase + 8) 0
    Function.update (Function.update (Function.update mPre (vmBase + 7) 0) (physFP + 3) 0) (physFP + 4) 0 a =
      if a = physFP + 4 then 0 else if a = physFP + 3 then 0 else if a = physFP + 2 then qLen
      else if a = physFP + 1 then qPtr else if a = physFP then site
      else if a = vmBase + 8 then 0 else if a = vmBase + 7 then 0 else if a = vmBase + 6 then qLen
      else m0 a := by
  dsimp only; simp only [Function.update_apply]
  split_ifs <;> first | rfl | (simp only [*]) | omega

private theorem vmYieldReturn_mem_some {vmBase frameBase fp site qPtr qLen hLen : Nat}
    (hFrame16 : 16 ≤ frameBase) (m0 : Nat → Nat) (a : Nat) :
    let physFP := vmBase + frameBase + fp
    let mPre := Function.update (Function.update (Function.update (Function.update m0 physFP site)
      (physFP + 1) qPtr) (physFP + 2) qLen) (vmBase + 8) 0
    Function.update (Function.update
      (Function.update (Function.update (Function.update mPre (vmBase + 7) 0) (vmBase + 6) hLen) (physFP + 2) hLen)
      (physFP + 3) 0) (physFP + 4) 0 a =
      if a = physFP + 4 then 0 else if a = physFP + 3 then 0 else if a = physFP + 2 then hLen
      else if a = physFP + 1 then qPtr else if a = physFP then site
      else if a = vmBase + 8 then 0 else if a = vmBase + 7 then 0 else if a = vmBase + 6 then hLen
      else m0 a := by
  dsimp only; simp only [Function.update_apply]
  split_ifs <;> first | rfl | omega

private theorem vmYieldReturn_mem_skip {vmBase frameBase fp site qPtr qLen outPtr : Nat}
    (hFrame16 : 16 ≤ frameBase) (m0 : Nat → Nat)
    (hm6 : m0 (vmBase + 6) = qLen) (hm7 : m0 (vmBase + 7) = outPtr) (a : Nat) :
    let physFP := vmBase + frameBase + fp
    let mPre := Function.update (Function.update (Function.update (Function.update m0 physFP site)
      (physFP + 1) qPtr) (physFP + 2) qLen) (vmBase + 8) 0
    Function.update (Function.update mPre (physFP + 3) outPtr) (physFP + 4) 0 a =
      if a = physFP + 4 then 0 else if a = physFP + 3 then outPtr else if a = physFP + 2 then qLen
      else if a = physFP + 1 then qPtr else if a = physFP then site
      else if a = vmBase + 8 then 0 else if a = vmBase + 7 then outPtr else if a = vmBase + 6 then qLen
      else m0 a := by
  dsimp only; simp only [Function.update_apply]
  split_ifs <;> first | rfl | (simp only [*]) | omega

theorem vmYieldReturnBlock_spec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : Nat} (hr : 16 ≤ r) {w vmBase loopPC : Nat} (_hw64 : 64 ≤ w) {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} {layout : VMLayout} {prog : VMProg}
    (clampHaltLen? : Option Nat)
    (hWF : layout.WellFormed prog)
    (hBlk : BlockAt p o (vmYieldReturnBlock hr vmBase loopPC clampHaltLen? o))
    (hLoopOut : ¬ InR o (o + (vmYieldReturnBlock hr vmBase loopPC clampHaltLen? o).length) loopPC)
    (stY : VMState) (site qPtr qLen outPtr : Nat) (b0' : Nat → Nat)
    (hFitFrameFP : Fits w (vmBase + layout.frameBase + stY.fp + 4))
    (hStackCap : 3 * stY.callStack.length ≤ layout.frameBase - layout.callStackBase)
    (hFitClamp : match clampHaltLen? with | none => True | some hLen => Fits w hLen)
    (c0 : RAMCfg r) (hpc0 : c0.pc = o)
    (hRel0 : VMStateRel vmBase layout prog
      { stY with advSite := site, qPtr := qPtr, qLen := qLen, outPtr := outPtr,
                 outLen := c0.data.mem (vmBase + 8), bank0 := b0' } c0) :
    let qLen' := if site = 0 then clampHaltLen?.getD qLen else qLen
    let outPtr' := if site = 0 then 0 else outPtr
    ∃ cEnd : RAMCfg r,
      (∀ T, c0.time + 36 ≤ T →
        runIn (spec := spec) w M p o (o + (vmYieldReturnBlock hr vmBase loopPC clampHaltLen? o).length) T c0 =
          pure (some cEnd)) ∧
      cEnd.pc = loopPC ∧
      cEnd.time ≤ c0.time + 36 ∧
      cEnd.queries = c0.queries ∧
      VMStateRel vmBase layout prog (setYieldRegs stY site qPtr qLen' outPtr' 0 b0') cEnd ∧
      (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = c0.data.regs i) := by
  dsimp only
  have hFrame16 : 16 ≤ layout.frameBase := by
    have h1 := hWF.fnTable_ge; have h2 := hWF.code_ge; have h3 := hWF.callStack_ge; have h4 := hWF.frame_ge
    clear * - h1 h2 h3 h4; omega
  let physFP := vmBase + layout.frameBase + stY.fp
  let r0 := vmReg hr 0 (by decide);  let r1 := vmReg hr 1 (by decide)
  let r2 := vmReg hr 2 (by decide);  let r3 := vmReg hr 3 (by decide)
  let r4 := vmReg hr 4 (by decide);  let r5 := vmReg hr 5 (by decide)
  let r6 := vmReg hr 6 (by decide);  let r7 := vmReg hr 7 (by decide)
  let thenBlk : RAMProgram r := match clampHaltLen? with
    | none => [.const r5 0, .store r3 r6]
    | some hLen => [.const r5 0, .store r3 r6, .const r7 hLen,
        .const r3 (vmBase + 6), .store r3 r7, .store r2 r7]
  let blkPre : RAMProgram r :=
    [ .const r0 vmBase, .const r1 1, .const r2 (vmBase + 13), .load r2 r2,
      .bin .add r2 r0 r2, .const r3 (vmBase + 2), .load r3 r3, .bin .add r2 r2 r3,
      .const r3 (vmBase + 4), .load r4 r3, .store r2 r4, .bin .add r2 r2 r1,
      .const r3 (vmBase + 5), .load r5 r3, .store r2 r5, .bin .add r2 r2 r1,
      .const r3 (vmBase + 6), .load r5 r3, .store r2 r5, .const r6 0,
      .const r3 (vmBase + 8), .store r3 r6, .const r3 (vmBase + 7), .load r5 r3 ]
  let blkSuf : RAMProgram r :=
    [ .bin .add r2 r2 r1, .store r2 r5, .bin .add r2 r2 r1, .store r2 r6 ]
  have hLenTot : (vmYieldReturnBlock hr vmBase loopPC clampHaltLen? o).length = 26 + thenBlk.length + 5 := by
    cases clampHaltLen? <;> rfl
  have hBlkSplit : BlockAt p o
      ((blkPre ++ [.branch (.eq r4 r6) (o + 26), .jump (o + 26 + thenBlk.length)]) ++
        (thenBlk ++ (blkSuf ++ [.jump loopPC]))) := by
    cases clampHaltLen? <;> exact hBlk
  have hBlkPre : BlockAt p o blkPre := hBlkSplit.left.left
  have hpBr : p[o + 24]? = some (.branch (.eq r4 r6) (o + 26)) := by
    have h := hBlkSplit.left.right
    simp only [blkPre, List.length_cons, List.length_nil] at h
    simpa using h.get (i := 0) (by simp)
  have hpJmpSkip : p[o + 25]? = some (.jump (o + 26 + thenBlk.length)) := by
    have h := hBlkSplit.left.right
    simp only [blkPre, List.length_cons, List.length_nil] at h
    simpa [Nat.add_assoc] using h.get (i := 1) (by simp)
  have hBlkTail : BlockAt p (o + 26) (thenBlk ++ (blkSuf ++ [.jump loopPC])) := by
    have hr' := hBlkSplit.right
    simp only [List.length_append, blkPre, List.length_cons, List.length_nil] at hr'
    exact hr'
  have hBlkThen : BlockAt p (o + 26) thenBlk := hBlkTail.left
  have hBlkSufJump : BlockAt p (o + 26 + thenBlk.length) (blkSuf ++ [.jump loopPC]) := hBlkTail.right
  have hBlkSuf : BlockAt p (o + 26 + thenBlk.length) blkSuf := hBlkSufJump.left
  have hpJmpLoop : p[o + 26 + thenBlk.length + 4]? = some (.jump loopPC) := by
    have hr' := hBlkSufJump.right
    simp only [blkSuf, List.length_cons, List.length_nil] at hr'
    simpa using hr'.get (i := 0) (by simp)
  -- Fits helpers
  have hFits0 : Fits w 0 := fits_le (Nat.zero_le _) hFitFrameFP
  have hFits1 : Fits w 1 := fits_le (by clear * -; omega) hFitFrameFP
  have hFitsVm : Fits w vmBase := fits_le (by clear * -; omega) hFitFrameFP
  have hFitsVm2 : Fits w (vmBase + 2) := fits_le (by clear * - hFrame16; omega) hFitFrameFP
  have hFitsVm4 : Fits w (vmBase + 4) := fits_le (by clear * - hFrame16; omega) hFitFrameFP
  have hFitsVm5 : Fits w (vmBase + 5) := fits_le (by clear * - hFrame16; omega) hFitFrameFP
  have hFitsVm6 : Fits w (vmBase + 6) := fits_le (by clear * - hFrame16; omega) hFitFrameFP
  have hFitsVm7 : Fits w (vmBase + 7) := fits_le (by clear * - hFrame16; omega) hFitFrameFP
  have hFitsVm8 : Fits w (vmBase + 8) := fits_le (by clear * - hFrame16; omega) hFitFrameFP
  have hFitsVm13 : Fits w (vmBase + 13) := fits_le (by clear * - hFrame16; omega) hFitFrameFP
  have hFitsFB : Fits w (vmBase + layout.frameBase) := fits_le (by clear * -; omega) hFitFrameFP
  have hFitsFP0 : Fits w physFP := fits_le (by clear * -; dsimp only [physFP]; omega) hFitFrameFP
  have hFitsFP1 : Fits w (physFP + 1) := fits_le (by clear * -; dsimp only [physFP]; omega) hFitFrameFP
  have hFitsFP2 : Fits w (physFP + 2) := fits_le (by clear * -; dsimp only [physFP]; omega) hFitFrameFP
  have hFitsFP3 : Fits w (physFP + 3) := fits_le (by clear * -; dsimp only [physFP]; omega) hFitFrameFP
  have hFitsFP4 : Fits w (physFP + 4) := hFitFrameFP
  -- Memory lookups from hRel0
  have hm13 : c0.data.mem (vmBase + 13) = layout.frameBase := hRel0.frameSlot
  have hm2 : c0.data.mem (vmBase + 2) = stY.fp := hRel0.fp
  have hm4 : c0.data.mem (vmBase + 4) = site := hRel0.advSite
  have hm5 : c0.data.mem (vmBase + 5) = qPtr := hRel0.qPtr
  have hm6 : c0.data.mem (vmBase + 6) = qLen := hRel0.qLen
  have hm7 : c0.data.mem (vmBase + 7) = outPtr := hRel0.outPtr
  -- Address non-aliasing for blkPre loads
  have hne5_0 : vmBase + 5 ≠ physFP := by dsimp only [physFP]; clear * - hFrame16; omega
  have hne6_1 : vmBase + 6 ≠ physFP + 1 := by dsimp only [physFP]; clear * - hFrame16; omega
  have hne6_0 : vmBase + 6 ≠ physFP := by dsimp only [physFP]; clear * - hFrame16; omega
  have hne7_8 : vmBase + 7 ≠ vmBase + 8 := by clear * -; omega
  have hne7_2 : vmBase + 7 ≠ physFP + 2 := by dsimp only [physFP]; clear * - hFrame16; omega
  have hne7_1 : vmBase + 7 ≠ physFP + 1 := by dsimp only [physFP]; clear * - hFrame16; omega
  have hne7_0 : vmBase + 7 ≠ physFP := by dsimp only [physFP]; clear * - hFrame16; omega
  -- Execute blkPre (24 straight-line insns)
  let mPre : Nat → Nat :=
    Function.update
      (Function.update
        (Function.update
          (Function.update c0.data.mem physFP site)
          (physFP + 1) qPtr)
        (physFP + 2) qLen)
      (vmBase + 8) 0
  have hExecPre : ∃ c1, straightExec w blkPre c0 = some c1 ∧
      c1.pc = o + 24 ∧ c1.time = c0.time + 24 ∧ c1.queries = c0.queries ∧
      c1.data.mem = mPre ∧
      c1.data.regs r1 = 1 ∧ c1.data.regs r2 = physFP + 2 ∧ c1.data.regs r3 = vmBase + 7 ∧
      c1.data.regs r4 = site ∧ c1.data.regs r5 = outPtr ∧ c1.data.regs r6 = 0 ∧
      (∀ i : Fin r, 16 ≤ i.val → c1.data.regs i = c0.data.regs i) := by
    have hE : ∃ c1, straightExec w blkPre c0 = some c1 := by
      simp [blkPre, straightExec, straightStep, adv, RAMData.set, RAMBinOp.eval,
        r0, r1, r2, r3, r4, r5, r6, vmReg, physFP,
        hFits0, hFits1, hFitsVm, hFitsVm2, hFitsVm4, hFitsVm5, hFitsVm6, hFitsVm7, hFitsVm8, hFitsVm13,
        hFitsFB, hFitsFP0, hFitsFP1, hFitsFP2,
        hm13, hm2, hm4, hm5, hm6, hm7,
        Function.update_of_ne hne5_0, Function.update_of_ne hne6_1, Function.update_of_ne hne6_0,
        Function.update_of_ne hne7_2, Function.update_of_ne hne7_1,
        Function.update_of_ne hne7_0]
    obtain ⟨c1, hc1⟩ := hE
    have hEq : c1 = _ := Option.some.inj (by
      simpa [blkPre, straightExec, straightStep, adv, RAMData.set, RAMBinOp.eval,
        r0, r1, r2, r3, r4, r5, r6, vmReg, physFP,
        hFits0, hFits1, hFitsVm, hFitsVm2, hFitsVm4, hFitsVm5, hFitsVm6, hFitsVm7, hFitsVm8, hFitsVm13,
        hFitsFB, hFitsFP0, hFitsFP1, hFitsFP2,
        hm13, hm2, hm4, hm5, hm6, hm7,
        Function.update_of_ne hne5_0, Function.update_of_ne hne6_1, Function.update_of_ne hne6_0,
        Function.update_of_ne hne7_8, Function.update_of_ne hne7_2, Function.update_of_ne hne7_1,
        Function.update_of_ne hne7_0] using hc1.symm)
    refine ⟨c1, hc1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEq]; simp [hpc0]
    · rw [hEq]
    · rw [hEq]
    · rw [hEq]
    · rw [hEq]; simp [r1, vmReg]
    · rw [hEq]; simp [r2, vmReg, physFP]
    · rw [hEq]; simp [r3, vmReg]
    · rw [hEq]; simp [r4, vmReg]
    · rw [hEq]; simp [r5, vmReg]
    · rw [hEq]; simp [r6, vmReg]
    · intro i hi; rw [hEq]; dsimp only
      repeat rw [update_fin_lt16 (by simp) hi]
  obtain ⟨c1, hEPre, hpc1, ht1, hq1, hmPre, hr1_1, hr2_1, hr3_1, hr4_1, hr5_1, hr6_1, hregs1⟩ := hExecPre
  have hSPre := straightExec_blockSpec (spec := spec) (w := w) (M := M) o blkPre c0 c1 hBlkPre hpc0 hEPre
  -- Helper: finish `blkSuf ++ [.jump loopPC]` from any c2 at `o + 26 + thenBlk.length`
  have hFinish : ∀ (c2 : RAMCfg r) (outV : Nat) (m2 : Nat → Nat),
      c2.pc = o + 26 + thenBlk.length → c2.time ≤ c0.time + 31 → c2.queries = c0.queries →
      c2.data.mem = m2 →
      c2.data.regs r1 = 1 → c2.data.regs r2 = physFP + 2 →
      c2.data.regs r5 = outV → c2.data.regs r6 = 0 →
      (∀ i : Fin r, 16 ≤ i.val → c2.data.regs i = c0.data.regs i) →
      ∃ cEnd : RAMCfg r,
        (∀ T, c0.time + 36 ≤ T →
          runIn (spec := spec) w M p o (o + (vmYieldReturnBlock hr vmBase loopPC clampHaltLen? o).length) T c2 =
            pure (some cEnd)) ∧
        cEnd.pc = loopPC ∧ cEnd.time ≤ c0.time + 36 ∧ cEnd.queries = c0.queries ∧
        cEnd.data.mem = Function.update (Function.update m2 (physFP + 3) outV) (physFP + 4) 0 ∧
        (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = c0.data.regs i) := by
    intro c2 outV m2 hpc2 ht2 hq2 hm2_ hr1_2 hr2_2 hr5_2 hr6_2 hregs2
    simp only [r1, r2, r5, r6, vmReg] at hr1_2 hr2_2 hr5_2 hr6_2
    have hESuf : ∃ c3, straightExec w blkSuf c2 = some c3 ∧
        c3.pc = o + 26 + thenBlk.length + 4 ∧ c3.time = c2.time + 4 ∧ c3.queries = c0.queries ∧
        c3.data.mem = Function.update (Function.update m2 (physFP + 3) outV) (physFP + 4) 0 ∧
        (∀ i : Fin r, 16 ≤ i.val → c3.data.regs i = c0.data.regs i) := by
      have hFP23 : physFP + 2 + 1 = physFP + 3 := by clear * -; omega
      have hFP34 : physFP + 3 + 1 = physFP + 4 := by clear * -; omega
      have hE : ∃ c3, straightExec w blkSuf c2 = some c3 := by
        simp [blkSuf, straightExec, straightStep, adv, RAMData.set, RAMBinOp.eval,
          r1, r2, r5, r6, vmReg, hr1_2, hr2_2, hr5_2, hr6_2, hFP23, hFP34, hFitsFP3, hFitsFP4]
      obtain ⟨c3, hc3⟩ := hE
      have hEq : c3 = _ := Option.some.inj (by
        simpa [blkSuf, straightExec, straightStep, adv, RAMData.set, RAMBinOp.eval,
          r1, r2, r5, r6, vmReg, hr1_2, hr2_2, hr5_2, hr6_2, hFP23, hFP34, hFitsFP3, hFitsFP4] using hc3.symm)
      refine ⟨c3, hc3, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hEq]; simp [hpc2]
      · rw [hEq]
      · rw [hEq]; exact hq2
      · rw [hEq]; simp [hm2_]
      · intro i hi; rw [hEq]; dsimp only
        repeat rw [update_fin_lt16 (by simp) hi]
        exact hregs2 i hi
    obtain ⟨c3, hE3, hpc3, ht3, hq3, hm3, hregs3⟩ := hESuf
    have hSSuf := straightExec_blockSpec (spec := spec) (w := w) (M := M)
      (o + 26 + thenBlk.length) blkSuf c2 c3 hBlkSuf hpc2 hE3
    let cEnd : RAMCfg r := { c3 with pc := loopPC, time := c3.time + 1 }
    refine ⟨cEnd, ?_, rfl, by dsimp only [cEnd]; clear * - ht2 ht3; omega, hq3, hm3, hregs3⟩
    intro T hT
    rw [runIn_sub w M p (a := o + 26 + thenBlk.length) (b := o + 26 + thenBlk.length + 4) T
      (by rw [hLenTot]; clear * -; omega)]
    have hRun3 := hSSuf.run c2 ⟨hpc2, rfl⟩ T (by simp [blkSuf]; clear * - ht2 hT; omega)
    simp only [blkSuf, List.length_cons, List.length_nil] at hRun3
    rw [hRun3, obind_pure_some]
    rw [runIn_step _ _ _ _ _ _ _ (by simp [InR, hLenTot, hpc3]; clear * -; omega) (by clear * - ht2 ht3 hT; omega)]
    have hStepJ : ramStepWithin (spec := spec) w M T p c3 = pure (.next cEnd) := by
      simp [ramStepWithin, ramStep, ramInstrPreCost, hpc3, hpJmpLoop,
        show c3.time + 1 ≤ T by clear * - ht2 ht3 hT; omega, cEnd]
    rw [hStepJ, pure_bind]
    simp only [runInK, show c3.time < cEnd.time by simp [cEnd], ↓reduceIte]
    exact runIn_out _ _ _ _ _ _ _ hLoopOut
  -- Case split on site = 0
  by_cases hSite : site = 0
  · -- Branch taken to o + 26, execute thenBlk, then suffix + jump loopPC
    let cBr : RAMCfg r := { c1 with pc := o + 26, time := c1.time + 1 }
    have hRunPreBr : ∀ T, c0.time + 36 ≤ T →
        runIn (spec := spec) w M p o (o + (vmYieldReturnBlock hr vmBase loopPC clampHaltLen? o).length) T c0 =
          runIn (spec := spec) w M p o (o + (vmYieldReturnBlock hr vmBase loopPC clampHaltLen? o).length) T cBr := by
      intro T hT
      rw [runIn_sub w M p (a := o) (b := o + 24) T (by rw [hLenTot]; clear * -; omega)]
      have hRun1 := hSPre.run c0 ⟨hpc0, rfl⟩ T (by simp [blkPre]; clear * - hT; omega)
      simp only [blkPre, List.length_cons, List.length_nil] at hRun1
      rw [hRun1, obind_pure_some]
      rw [runIn_step _ _ _ _ _ _ _ (by simp [InR, hLenTot, hpc1]; clear * -; omega) (by clear * - ht1 hT; omega)]
      have hStepB : ramStepWithin (spec := spec) w M T p c1 = pure (.next cBr) := by
        simp [ramStepWithin, ramStep, ramInstrPreCost, hpc1, hpBr, hr4_1, hr6_1, hSite,
          show c1.time + 1 ≤ T by clear * - ht1 hT; omega, cBr]
      rw [hStepB, pure_bind]
      simp only [runInK, show c1.time < cBr.time by simp [cBr], ↓reduceIte]
    cases clampHaltLen? with
    | none =>
        have hr1_b : cBr.data.regs r1 = 1 := hr1_1
        have hr2_b : cBr.data.regs r2 = physFP + 2 := hr2_1
        have hr3_b : cBr.data.regs r3 = vmBase + 7 := hr3_1
        have hr6_b : cBr.data.regs r6 = 0 := hr6_1
        simp only [r1, r2, r3, r6, vmReg] at hr1_b hr2_b hr3_b hr6_b
        have hEThen : ∃ c2, straightExec w thenBlk cBr = some c2 ∧
            c2.pc = o + 26 + thenBlk.length ∧ c2.time = cBr.time + 2 ∧ c2.queries = c0.queries ∧
            c2.data.mem = Function.update mPre (vmBase + 7) 0 ∧
            c2.data.regs r1 = 1 ∧ c2.data.regs r2 = physFP + 2 ∧
            c2.data.regs r5 = 0 ∧ c2.data.regs r6 = 0 ∧
            (∀ i : Fin r, 16 ≤ i.val → c2.data.regs i = c0.data.regs i) := by
          have hE : ∃ c2, straightExec w thenBlk cBr = some c2 := by
            simp [thenBlk, straightExec, straightStep, adv, RAMData.set, r3, r5, r6, vmReg, hFits0]
          obtain ⟨c2, hc2⟩ := hE
          have hEq : c2 = _ := Option.some.inj (by
            simpa [thenBlk, straightExec, straightStep, adv, RAMData.set, r3, r5, r6, vmReg,
              hFits0, hr3_b, hr6_b] using hc2.symm)
          refine ⟨c2, hc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hEq]; simp [cBr, thenBlk]
          · rw [hEq]
          · rw [hEq]; exact hq1
          · rw [hEq]; simp [cBr, hmPre]
          · rw [hEq]; simp [r1, vmReg, hr1_b]
          · rw [hEq]; simp [r2, vmReg, hr2_b]
          · rw [hEq]; simp [r5, vmReg]
          · rw [hEq]; simp [r6, vmReg, hr6_b]
          · intro i hi; rw [hEq]; dsimp only
            repeat rw [update_fin_lt16 (by simp) hi]
            exact hregs1 i hi
        obtain ⟨c2, hE2, hpc2, ht2, hq2, hm2_, hr1_2, hr2_2, hr5_2, hr6_2, hregs2⟩ := hEThen
        have hSThen := straightExec_blockSpec (spec := spec) (w := w) (M := M) (o + 26) thenBlk cBr c2 hBlkThen rfl hE2
        obtain ⟨cEnd, hRunEnd, hpcEnd, htEnd, hqEnd, hmEnd, hregsEnd⟩ :=
          hFinish c2 0 (Function.update mPre (vmBase + 7) 0) hpc2
            (by simp only [cBr] at ht2; clear * - ht1 ht2; omega) hq2 hm2_ hr1_2 hr2_2 hr5_2 hr6_2 hregs2
        refine ⟨cEnd, ?_, hpcEnd, htEnd, hqEnd, ?_, hregsEnd⟩
        · intro T hT
          rw [hRunPreBr T hT]
          rw [runIn_sub w M p (a := o + 26) (b := o + 26 + thenBlk.length) T (by rw [hLenTot]; clear * -; omega)]
          have hRunT := hSThen.run cBr ⟨rfl, rfl⟩ T (by simp [thenBlk, cBr]; clear * - ht1 hT; omega)
          rw [hRunT, obind_pure_some]
          exact hRunEnd T hT
        · have hQ1 : (if site = 0 then (none : Option Nat).getD qLen else qLen) = qLen := by simp [hSite]
          have hO1 : (if site = 0 then 0 else outPtr) = 0 := by simp [hSite]
          rw [hQ1, hO1]
          exact vmYieldReturn_vmStateRel hWF hFrame16 stY site qPtr qLen outPtr b0' hStackCap c0 cEnd hRel0 qLen 0 hqEnd
            (fun a => by rw [hmEnd]; exact vmYieldReturn_mem_none hFrame16 c0.data.mem hm6 a)
    | some hLen =>
        have hr1_b : cBr.data.regs r1 = 1 := hr1_1
        have hr2_b : cBr.data.regs r2 = physFP + 2 := hr2_1
        have hr3_b : cBr.data.regs r3 = vmBase + 7 := hr3_1
        have hr6_b : cBr.data.regs r6 = 0 := hr6_1
        simp only [r1, r2, r3, r6, vmReg] at hr1_b hr2_b hr3_b hr6_b
        have hEThen : ∃ c2, straightExec w thenBlk cBr = some c2 ∧
            c2.pc = o + 26 + thenBlk.length ∧ c2.time = cBr.time + 6 ∧ c2.queries = c0.queries ∧
            c2.data.mem = Function.update (Function.update (Function.update mPre (vmBase + 7) 0) (vmBase + 6) hLen) (physFP + 2) hLen ∧
            c2.data.regs r1 = 1 ∧ c2.data.regs r2 = physFP + 2 ∧
            c2.data.regs r5 = 0 ∧ c2.data.regs r6 = 0 ∧
            (∀ i : Fin r, 16 ≤ i.val → c2.data.regs i = c0.data.regs i) := by
          have hE : ∃ c2, straightExec w thenBlk cBr = some c2 := by
            simp [thenBlk, straightExec, straightStep, adv, RAMData.set, r2, r3, r5, r6, r7, vmReg,
              hFits0, hFitClamp, hFitsVm6]
          obtain ⟨c2, hc2⟩ := hE
          have hEq : c2 = _ := Option.some.inj (by
            simpa [thenBlk, straightExec, straightStep, adv, RAMData.set, r2, r3, r5, r6, r7, vmReg,
              hFits0, hFitClamp, hFitsVm6, hr2_b, hr3_b, hr6_b] using hc2.symm)
          refine ⟨c2, hc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hEq]; simp [cBr, thenBlk]
          · rw [hEq]
          · rw [hEq]; exact hq1
          · rw [hEq]; simp [cBr, hmPre]
          · rw [hEq]; simp [r1, vmReg, hr1_b]
          · rw [hEq]; simp [r2, vmReg, hr2_b]
          · rw [hEq]; simp [r5, vmReg]
          · rw [hEq]; simp [r6, vmReg, hr6_b]
          · intro i hi; rw [hEq]; dsimp only
            repeat rw [update_fin_lt16 (by simp) hi]
            exact hregs1 i hi
        obtain ⟨c2, hE2, hpc2, ht2, hq2, hm2_, hr1_2, hr2_2, hr5_2, hr6_2, hregs2⟩ := hEThen
        have hSThen := straightExec_blockSpec (spec := spec) (w := w) (M := M) (o + 26) thenBlk cBr c2 hBlkThen rfl hE2
        obtain ⟨cEnd, hRunEnd, hpcEnd, htEnd, hqEnd, hmEnd, hregsEnd⟩ :=
          hFinish c2 0 (Function.update (Function.update (Function.update mPre (vmBase + 7) 0) (vmBase + 6) hLen) (physFP + 2) hLen)
            hpc2 (by simp only [cBr] at ht2; clear * - ht1 ht2; omega) hq2 hm2_ hr1_2 hr2_2 hr5_2 hr6_2 hregs2
        refine ⟨cEnd, ?_, hpcEnd, htEnd, hqEnd, ?_, hregsEnd⟩
        · intro T hT
          rw [hRunPreBr T hT]
          rw [runIn_sub w M p (a := o + 26) (b := o + 26 + thenBlk.length) T (by rw [hLenTot]; clear * -; omega)]
          have hRunT := hSThen.run cBr ⟨rfl, rfl⟩ T (by simp [thenBlk, cBr]; clear * - ht1 hT; omega)
          rw [hRunT, obind_pure_some]
          exact hRunEnd T hT
        · have hQ1 : (if site = 0 then (some hLen).getD qLen else qLen) = hLen := by simp [hSite]
          have hO1 : (if site = 0 then 0 else outPtr) = 0 := by simp [hSite]
          rw [hQ1, hO1]
          exact vmYieldReturn_vmStateRel hWF hFrame16 stY site qPtr qLen outPtr b0' hStackCap c0 cEnd hRel0 hLen 0 hqEnd
            (fun a => by rw [hmEnd]; exact vmYieldReturn_mem_some hFrame16 c0.data.mem a)
  · -- Branch not taken (site ≠ 0): fall through to o + 25, jump to o + 26 + thenBlk.length
    let cFall : RAMCfg r := { c1 with pc := o + 25, time := c1.time + 1 }
    let cSkip : RAMCfg r := { cFall with pc := o + 26 + thenBlk.length, time := cFall.time + 1 }
    obtain ⟨cEnd, hRunEnd, hpcEnd, htEnd, hqEnd, hmEnd, hregsEnd⟩ :=
      hFinish cSkip outPtr mPre rfl (by simp only [cSkip, cFall]; clear * - ht1; omega) hq1 hmPre hr1_1 hr2_1 hr5_1 hr6_1 hregs1
    refine ⟨cEnd, ?_, hpcEnd, htEnd, hqEnd, ?_, hregsEnd⟩
    · intro T hT
      rw [runIn_sub w M p (a := o) (b := o + 24) T (by rw [hLenTot]; clear * -; omega)]
      have hRun1 := hSPre.run c0 ⟨hpc0, rfl⟩ T (by simp [blkPre]; clear * - hT; omega)
      simp only [blkPre, List.length_cons, List.length_nil] at hRun1
      rw [hRun1, obind_pure_some]
      rw [runIn_step _ _ _ _ _ _ _ (by simp [InR, hLenTot, hpc1]; clear * -; omega) (by clear * - ht1 hT; omega)]
      have hStepB : ramStepWithin (spec := spec) w M T p c1 = pure (.next cFall) := by
        simp [ramStepWithin, ramStep, ramInstrPreCost, hpc1, hpBr, hr4_1, hr6_1, hSite,
          show c1.time + 1 ≤ T by clear * - ht1 hT; omega, cFall]
      rw [hStepB, pure_bind]
      simp only [runInK, show c1.time < cFall.time by simp [cFall], ↓reduceIte]
      rw [runIn_step _ _ _ _ _ _ _ (by simp [InR, hLenTot, cFall]; clear * -; omega) (by simp only [cFall]; clear * - ht1 hT; omega)]
      have hStepJ : ramStepWithin (spec := spec) w M T p cFall = pure (.next cSkip) := by
        simp [ramStepWithin, ramStep, ramInstrPreCost, hpJmpSkip, cFall, cSkip,
          show c1.time + 1 + 1 ≤ T by clear * - ht1 hT; omega]
      rw [hStepJ, pure_bind]
      simp only [runInK, show cFall.time < cSkip.time by simp [cSkip], ↓reduceIte]
      exact hRunEnd T hT
    · simp only [hSite, ↓reduceIte]
      exact vmYieldReturn_vmStateRel hWF hFrame16 stY site qPtr qLen outPtr b0' hStackCap c0 cEnd hRel0 qLen outPtr hqEnd
        (fun a => by rw [hmEnd]; exact vmYieldReturn_mem_skip hFrame16 c0.data.mem hm6 hm7 a)

/-- Exact deterministic simulation of `vmPauseHaltBlock`: backs up Bank 0 `[0 .. backupLen)`
into `[vmBase + 16 .. vmBase + 16 + backupLen)` and halts with `unpackWords w stP.mem ptr len`
while preserving `VMStateRel` and adversary registers `≥ 16`. -/
private theorem vmPauseHalt_vmStateRel {r : Nat}
    {vmBase backupLen : Nat} {layout : VMLayout} {prog : VMProg}
    (hWF : layout.WellFormed prog) (hBkFits : 16 + backupLen ≤ layout.fnTableBase)
    {stP : VMState} {c0 cEnd : RAMCfg r}
    (hRel0 : VMStateRel vmBase layout prog stP c0)
    (hqEnd : cEnd.queries = c0.queries)
    (hMemOut : ∀ a, (a < vmBase + 16 ∨ vmBase + 16 + backupLen ≤ a) → cEnd.data.mem a = c0.data.mem a) :
    VMStateRel vmBase layout prog stP cEnd := by
  have hfn := hWF.fnTable_ge; have hcd := hWF.code_ge; have hcs := hWF.callStack_ge; have hfr := hWF.frame_ge
  have hSlot : ∀ k, k < 16 → cEnd.data.mem (vmBase + k) = c0.data.mem (vmBase + k) := fun k hk =>
    hMemOut (vmBase + k) (Or.inl (Nat.add_lt_add_left hk vmBase))
  refine
    { curFn := by rw [hSlot 0 (by decide)]; exact hRel0.curFn
      pc := by rw [hSlot 1 (by decide)]; exact hRel0.pc
      fp := by rw [hSlot 2 (by decide)]; exact hRel0.fp
      hp := by rw [hSlot 3 (by decide)]; exact hRel0.hp
      advSite := by rw [hSlot 4 (by decide)]; exact hRel0.advSite
      qPtr := by rw [hSlot 5 (by decide)]; exact hRel0.qPtr
      qLen := by rw [hSlot 6 (by decide)]; exact hRel0.qLen
      outPtr := by rw [hSlot 7 (by decide)]; exact hRel0.outPtr
      outLen := by rw [hSlot 8 (by decide)]; exact hRel0.outLen
      csp := by rw [hSlot 9 (by decide)]; exact hRel0.csp
      fnTableSlot := by rw [hSlot 10 (by decide)]; exact hRel0.fnTableSlot
      codeSlot := by rw [hSlot 11 (by decide)]; exact hRel0.codeSlot
      callStackSlot := by rw [hSlot 12 (by decide)]; exact hRel0.callStackSlot
      frameSlot := by rw [hSlot 13 (by decide)]; exact hRel0.frameSlot
      progLoaded := programLoaded_congr hWF hRel0.progLoaded
        (fun a ha1 _ => hMemOut a (Or.inr (by clear * - ha1 hBkFits; omega)))
      stackLoaded := callStackLoaded_congr hRel0.stackLoaded
        (fun a ha1 _ => hMemOut a (Or.inr (by clear * - ha1 hBkFits hcd hcs; omega)))
      dataMem := fun a => by
        rw [hMemOut (vmBase + layout.frameBase + a) (Or.inr (by clear * - hBkFits hcd hcs hfr; omega))]
        exact hRel0.dataMem a
      bank0Mem := fun a ha => by
        rw [hMemOut a (Or.inl (by clear * - ha; omega))]
        exact hRel0.bank0Mem a ha
      queriesEq := by rw [hqEnd]; exact hRel0.queriesEq }

theorem vmPauseHaltBlock_spec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : Nat} (hr : 16 ≤ r) {w vmBase backupLen haltPC : Nat}
    (hw64 : 64 ≤ w) {p : RAMProgram r} {layout : VMLayout} {prog : VMProg}
    (hWF : layout.WellFormed prog)
    (hBlk : BlockAt p haltPC (vmPauseHaltBlock hr vmBase backupLen haltPC))
    (hBkFits : 16 + backupLen ≤ layout.fnTableBase)
    (hBkVm : backupLen ≤ vmBase)
    {stP : VMState} {ptr len : Nat} {c0 : RAMCfg r}
    (hpc0 : c0.pc = haltPC)
    (hRel0 : VMStateRel vmBase layout prog stP c0)
    (hr1_0 : c0.data.regs (vmReg hr 1 (by omega)) = vmBase + layout.frameBase + ptr)
    (hr2_0 : c0.data.regs (vmReg hr 2 (by omega)) = len)
    (hFitFrame : Fits w (vmBase + layout.frameBase + ptr + wordsFor w len))
    (hFitBk : Fits w (vmBase + 16 + backupLen))
    {maxTime F : Nat}
    (hBudget : c0.time + 7 * backupLen + 7 + wordsFor w len ≤ maxTime)
    (hFuel : maxTime ≤ c0.time + F) :
    ∃ cEnd : RAMCfg r,
      ramRunWithin (spec := spec) w RAMMacros.none p maxTime F c0 =
        pure (some (unpackWords w stP.mem ptr len, cEnd)) ∧
      cEnd.time ≤ c0.time + 7 * backupLen + 7 + wordsFor w len ∧
      cEnd.queries = c0.queries ∧
      VMStateRel vmBase layout prog stP cEnd ∧
      (∀ i < backupLen, cEnd.data.mem (vmBase + 16 + i) = stP.bank0 i) ∧
      (∀ i : Fin r, 16 ≤ i.val → cEnd.data.regs i = c0.data.regs i) := by
  have hw2 : 2 ≤ w := by clear * - hw64; omega
  have hFrame16 : 16 ≤ layout.frameBase := by
    have h1 := hWF.fnTable_ge; have h2 := hWF.code_ge; have h3 := hWF.callStack_ge; have h4 := hWF.frame_ge
    clear * - h1 h2 h3 h4; omega
  let r1 := vmReg hr 1 (by decide);  let r2 := vmReg hr 2 (by decide)
  let r6 := vmReg hr 6 (by decide);  let r7 := vmReg hr 7 (by decide)
  let r8 := vmReg hr 8 (by decide)
  let blkPre : RAMProgram r := [.const r6 (vmBase + 16), .const r7 0, .const r8 backupLen]
  have hBlkPre : BlockAt p haltPC blkPre := hBlk.left.left
  have hBlkCopy : BlockAt p (haltPC + 3) (copyFwdProg hr (haltPC + 3)) := by
    have h := hBlk.left.right
    simpa [List.length_cons, List.length_nil] using h
  have hpHalt : p[haltPC + 12]? = some (.halt r1 r2) := by
    have h := hBlk.right
    simp only [List.length_append, copyFwdProg_length, List.length_cons, List.length_nil] at h
    have h0 := h.get (i := 0) (by simp)
    simpa [Nat.add_assoc] using h0
  have hFits0 : Fits w 0 := fits_le (Nat.zero_le _) hFitBk
  have hFitsDst : Fits w (vmBase + 16) := fits_le (Nat.le_add_right _ _) hFitBk
  have hFitsBk : Fits w backupLen := fits_le (Nat.le_add_left _ _) hFitBk
  have hExecPre : ∃ c1, straightExec w blkPre c0 = some c1 ∧
      c1.pc = haltPC + 3 ∧ c1.time = c0.time + 3 ∧ c1.queries = c0.queries ∧
      c1.data.mem = c0.data.mem ∧
      c1.data.regs r1 = vmBase + layout.frameBase + ptr ∧ c1.data.regs r2 = len ∧
      c1.data.regs r6 = vmBase + 16 ∧ c1.data.regs r7 = 0 ∧ c1.data.regs r8 = backupLen ∧
      (∀ i : Fin r, 16 ≤ i.val → c1.data.regs i = c0.data.regs i) := by
    simp only [vmReg] at hr1_0 hr2_0
    have hE : ∃ c1, straightExec w blkPre c0 = some c1 := by
      simp [blkPre, straightExec, straightStep, adv, RAMData.set, r6, r7, r8, vmReg,
        hFitsDst, hFits0, hFitsBk]
    obtain ⟨c1, hc1⟩ := hE
    have hEq : c1 = _ := Option.some.inj (by
      simpa [blkPre, straightExec, straightStep, adv, RAMData.set, r6, r7, r8, vmReg,
        hFitsDst, hFits0, hFitsBk] using hc1.symm)
    refine ⟨c1, hc1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEq]; simp [hpc0]
    · rw [hEq]
    · rw [hEq]
    · rw [hEq]
    · rw [hEq]; simp [r1, vmReg, hr1_0]
    · rw [hEq]; simp [r2, vmReg, hr2_0]
    · rw [hEq]; simp [r6, vmReg]
    · rw [hEq]; simp [r7, vmReg]
    · rw [hEq]; simp [r8, vmReg]
    · intro i hi; rw [hEq]; dsimp only
      repeat rw [update_fin_lt16 (by simp) hi]
  obtain ⟨c1, hE1, hpc1, ht1, hq1, hm1, hr1_1, hr2_1, hr6_1, hr7_1, hr8_1, hregs1⟩ := hExecPre
  have hSPre := straightExec_blockSpec (spec := spec) (w := w) (M := RAMMacros.none) haltPC blkPre c0 c1 hBlkPre hpc0 hE1
  obtain ⟨gCopy, hCopy⟩ := copyFwdProg_spec (spec := spec) hr hw2 (M := RAMMacros.none) hBlkCopy
    c1.data.mem c1.data.regs (vmBase + 16) 0 backupLen hFitBk (by simpa using hFitsBk)
    (Or.inr (by clear * - hBkVm; omega))
  let c2 := gCopy c1
  have hPost2 : c2.pc = haltPC + 12 ∧ c2.time ≤ c0.time + 7 * backupLen + 6 ∧
      c2.data.mem = memCopyRange c0.data.mem c0.data.mem (vmBase + 16) 0 backupLen ∧
      c2.queries = c0.queries ∧
      c2.data.regs r1 = vmBase + layout.frameBase + ptr ∧ c2.data.regs r2 = len ∧
      (∀ i : Fin r, 16 ≤ i.val → c2.data.regs i = c0.data.regs i) := by
    have hP := hCopy.post c1 ⟨hpc1, rfl, rfl, hr6_1, hr7_1, hr8_1⟩ c2 (by simp [c2])
    rcases hP with ⟨⟨hpc2, _, hmem2, hq2, hregs2⟩, ht2⟩
    refine ⟨by clear * - hpc2; omega, by clear * - ht1 ht2; omega, hm1 ▸ hmem2, hq1 ▸ hq2, ?_, ?_, ?_⟩
    · rw [hregs2 r1 (Or.inl (by simp [r1, vmReg])), hr1_1]
    · rw [hregs2 r2 (Or.inl (by simp [r2, vmReg])), hr2_1]
    · intro i hi; rw [hregs2 i (Or.inr (by clear * - hi; omega)), hregs1 i hi]
  have hRun12 : runIn (spec := spec) w RAMMacros.none p haltPC (haltPC + 12) (c0.time + 7 * backupLen + 6) c0 =
      pure (some c2) := by
    rw [runIn_sub w RAMMacros.none p (a := haltPC) (b := haltPC + 3) (c0.time + 7 * backupLen + 6) (by clear * -; omega)]
    have hR1 := hSPre.run c0 ⟨hpc0, rfl⟩ (c0.time + 7 * backupLen + 6) (by simp [blkPre]; clear * -; omega)
    simp only [blkPre, List.length_cons, List.length_nil] at hR1
    rw [hR1, obind_pure_some]
    rw [runIn_sub w RAMMacros.none p (a := haltPC + 3) (b := haltPC + 12) (c0.time + 7 * backupLen + 6) (by clear * -; omega)]
    have hR2 := hCopy.run c1 ⟨hpc1, rfl, rfl, hr6_1, hr7_1, hr8_1⟩ (c0.time + 7 * backupLen + 6) (by clear * - ht1; omega)
    rw [hR2, obind_pure_some]
    exact runIn_out _ _ _ _ _ _ _ (by show ¬ InR haltPC (haltPC + 12) c2.pc; simp [InR, hPost2.1])
  let cEnd : RAMCfg r :=
    { c2 with
      time := c2.time + 1 + wordsFor w len
      touched := c2.touched ∪ Finset.Ico (vmBase + layout.frameBase + ptr)
        (vmBase + layout.frameBase + ptr + wordsFor w len) }
  have hMemOut : ∀ a, (a < vmBase + 16 ∨ vmBase + 16 + backupLen ≤ a) → c2.data.mem a = c0.data.mem a := by
    intro a ha; rw [hPost2.2.2.1]
    simp [memCopyRange, show ¬ (vmBase + 16 ≤ a ∧ a < vmBase + 16 + backupLen) by clear * - ha; omega]
  have hRelEnd : VMStateRel vmBase layout prog stP cEnd :=
    vmPauseHalt_vmStateRel hWF hBkFits hRel0 hPost2.2.2.2.1 hMemOut
  have hBkEnd : ∀ i < backupLen, cEnd.data.mem (vmBase + 16 + i) = stP.bank0 i := by
    intro i hi
    show c2.data.mem (vmBase + 16 + i) = stP.bank0 i
    rw [hPost2.2.2.1]
    simp only [memCopyRange, show vmBase + 16 ≤ vmBase + 16 + i ∧ vmBase + 16 + i < vmBase + 16 + backupLen by omega,
      and_self, ↓reduceIte]
    have hidx : 0 + (vmBase + 16 + i - (vmBase + 16)) = i := by omega
    rw [hidx, hRel0.bank0Mem i (by omega)]
  have hUnpEq : unpackWords w c2.data.mem (vmBase + layout.frameBase + ptr) len = unpackWords w stP.mem ptr len :=
    unpackWords_congr_shift fun i _ => by
      have hfn := hWF.fnTable_ge; have hcd := hWF.code_ge; have hcs := hWF.callStack_ge; have hfr := hWF.frame_ge
      rw [hMemOut (vmBase + layout.frameBase + ptr + i) (by omega),
        show vmBase + layout.frameBase + ptr + i = vmBase + layout.frameBase + (ptr + i) by omega]
      exact hRel0.dataMem (ptr + i)
  refine ⟨cEnd, ?_, by simp [cEnd]; omega, hPost2.2.2.2.1, hRelEnd, hBkEnd, hPost2.2.2.2.2.2.2⟩
  have hBridge := ramRunWithin_runIn_le (spec := spec) w p haltPC (haltPC + 12)
    (c0.time + 7 * backupLen + 6) maxTime (by omega)
    id (fun _ => pure (some (unpackWords w stP.mem ptr len, cEnd)))
    (7 * backupLen + 6) c0 F (by omega) hFuel
    (by rw [hRun12]; simp)
    (by
      intro c' hc' F' hF'
      rw [hRun12] at hc'
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
      subst hc'
      have hFRem : 1 ≤ F' := by omega
      obtain ⟨F'', hF''⟩ := Nat.exists_eq_add_of_le' hFRem
      rw [hF'', id_map, ramRunWithin]
      have hStepHalt : ramStepWithin (spec := spec) w RAMMacros.none maxTime p c2 =
          pure (.halt (unpackWords w stP.mem ptr len) cEnd) := by
        have hPreH : c2.time + (1 + wordsFor w len) ≤ maxTime := by omega
        have hPostH : c2.time + 1 + wordsFor w len ≤ maxTime := by omega
        simp [ramStepWithin, ramStep, ramInstrPreCost, hPost2.1, hpHalt,
          hPost2.2.2.2.2.1, hPost2.2.2.2.2.2.1, hFitFrame, hPreH, hPostH, hUnpEq, cEnd]
      rw [hStepHalt, pure_bind])
  simpa [hRun12, obind_pure_some] using hBridge

set_option maxHeartbeats 400000 in
/-- Exact deterministic `BlockSpec` for `stage2Prelude`: copies Stage-2 `ramLoad` input onto the
live VM heap at `stP.hp`, restores Bank 0 `[0 .. backupLen)` from `[vmBase + 16 ..)`, and
establishes `VMStateRel` at `mkStage2VMState` while preserving adversary registers `≥ 16`. -/
private theorem stage2Prelude_vmStateRel {r : Nat}
    {w vmBase : Nat} {layout : VMLayout} {prog : VMProg}
    (fn2Id fp₀ backupLen : Nat) (stP : VMState) (bs₂ : List Bool)
    (hWF : layout.WellFormed prog)
    (hFrame16 : 16 ≤ layout.frameBase)
    (hWsLen : (packBits w bs₂).length = wordsFor w bs₂.length)
    (hBkFits : 16 + backupLen ≤ layout.fnTableBase)
    (hBkIn : wordsFor w bs₂.length + 1 ≤ backupLen)
    (hBkVm : backupLen ≤ vmBase)
    {cSnap c0 c2 c4 c5 : RAMCfg r}
    (hMem0 : c0.data.mem = writeWords cSnap.data.mem 0 (bs₂.length :: packBits w bs₂))
    (hRelSnap : VMStateRel vmBase layout prog stP cSnap)
    (hBkSnap : ∀ i < backupLen, cSnap.data.mem (vmBase + 16 + i) = stP.bank0 i)
    (hm0_above : ∀ a, wordsFor w bs₂.length + 1 ≤ a → c0.data.mem a = cSnap.data.mem a)
    (hPost2_mem : c2.data.mem = memCopyRange c0.data.mem c0.data.mem (vmBase + layout.frameBase + stP.hp) 1 (wordsFor w bs₂.length))
    (hPost4_mem : c4.data.mem = memCopyRange c2.data.mem c2.data.mem 0 (vmBase + 16) backupLen)
    (hmem5 : c5.data.mem = Function.update
      (Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update c4.data.mem (vmBase + 0) fn2Id)
                (vmBase + 1) 0)
              (vmBase + 2) fp₀)
            (vmBase + 3) (stP.hp + wordsFor w bs₂.length))
          (vmBase + 9) 0)
        (vmBase + layout.frameBase + fp₀ + 1) stP.hp)
      (vmBase + layout.frameBase + fp₀ + 2) bs₂.length)
    (hq5 : c5.queries = 0) :
    VMStateRel vmBase layout prog (mkStage2VMState w fn2Id fp₀ stP bs₂) c5 := by
  set nw := wordsFor w bs₂.length
  have hMemAbove : ∀ a, vmBase ≤ a → c4.data.mem a = c2.data.mem a := by
    intro a ha; rw [hPost4_mem]
    simp [memCopyRange, show ¬ (a < backupLen) by clear * - ha hBkVm; omega]
  have hMemLowVm : ∀ a, vmBase ≤ a → a < vmBase + layout.frameBase → c4.data.mem a = cSnap.data.mem a := by
    intro a ha1 ha2
    rw [hMemAbove a ha1, hPost2_mem]
    simp only [memCopyRange, show ¬ (vmBase + layout.frameBase + stP.hp ≤ a ∧
      a < vmBase + layout.frameBase + stP.hp + nw) by clear * - ha2; omega, ↓reduceIte]
    exact hm0_above a (by clear * - ha1 hBkIn hBkVm; omega)
  have hLowOther : ∀ a, vmBase ≤ a → a < vmBase + layout.frameBase →
      a ≠ vmBase + 0 → a ≠ vmBase + 1 → a ≠ vmBase + 2 → a ≠ vmBase + 3 → a ≠ vmBase + 9 →
      c5.data.mem a = cSnap.data.mem a := by
    intro a ha1 ha2 h0 h1 h2 h3 h9
    rw [hmem5]; simp only [Function.update_apply]
    split_ifs <;> try omega
    exact hMemLowVm a ha1 ha2
  have hLowSlot : ∀ k, k < 14 → k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 9 →
      c5.data.mem (vmBase + k) = cSnap.data.mem (vmBase + k) :=
    fun k hk h0 h1 h2 h3 h9 => hLowOther (vmBase + k) (Nat.le_add_right _ _)
      (by clear * - hFrame16 hk; omega)
      (by clear * - h0; omega) (by clear * - h1; omega) (by clear * - h2; omega)
      (by clear * - h3; omega) (by clear * - h9; omega)
  refine
    { curFn := by rw [hmem5]; simp only [mkStage2VMState, Function.update_apply]; split_ifs <;> first | rfl | omega
      pc := by rw [hmem5]; simp only [mkStage2VMState, Function.update_apply]; split_ifs <;> first | rfl | omega
      fp := by rw [hmem5]; simp only [mkStage2VMState, Function.update_apply]; split_ifs <;> first | rfl | omega
      hp := by rw [hmem5]; simp only [mkStage2VMState, Function.update_apply, hWsLen]; split_ifs <;> first | rfl | omega
      advSite := by rw [hLowSlot 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRelSnap.advSite]; rfl
      qPtr := by rw [hLowSlot 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRelSnap.qPtr]; rfl
      qLen := by rw [hLowSlot 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRelSnap.qLen]; rfl
      outPtr := by rw [hLowSlot 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRelSnap.outPtr]; rfl
      outLen := by rw [hLowSlot 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRelSnap.outLen]; rfl
      csp := by rw [hmem5]; simp only [mkStage2VMState, Function.update_apply]; split_ifs <;> first | rfl | omega
      fnTableSlot := by rw [hLowSlot 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRelSnap.fnTableSlot]
      codeSlot := by rw [hLowSlot 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRelSnap.codeSlot]
      callStackSlot := by rw [hLowSlot 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRelSnap.callStackSlot]
      frameSlot := by rw [hLowSlot 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hRelSnap.frameSlot]
      progLoaded := by
        refine programLoaded_congr hWF hRelSnap.progLoaded fun a ha1 ha2 => ?_
        have h16 := hWF.fnTable_ge; have hfr := hWF.frame_ge
        exact hLowOther a (by clear * - ha1; omega) (by clear * - ha2 hfr; omega)
          (by clear * - ha1 h16; omega) (by clear * - ha1 h16; omega) (by clear * - ha1 h16; omega)
          (by clear * - ha1 h16; omega) (by clear * - ha1 h16; omega)
      stackLoaded := by simp [mkStage2VMState, InterpreterBulk.CallStackLoaded]
      dataMem := fun a => by
        rw [hmem5]; simp only [mkStage2VMState]
        by_cases ha2 : a = fp₀ + 2
        · subst ha2; simp [show vmBase + layout.frameBase + (fp₀ + 2) = vmBase + layout.frameBase + fp₀ + 2 by clear * -; omega]
        · rw [Function.update_of_ne (by clear * - ha2; omega), Function.update_of_ne ha2]
          by_cases ha1 : a = fp₀ + 1
          · subst ha1; simp [show vmBase + layout.frameBase + (fp₀ + 1) = vmBase + layout.frameBase + fp₀ + 1 by clear * -; omega]
          · rw [Function.update_of_ne (by clear * - ha1; omega), Function.update_of_ne ha1]
            rw [Function.update_of_ne (by clear * - hFrame16; omega),
              Function.update_of_ne (by clear * - hFrame16; omega),
              Function.update_of_ne (by clear * - hFrame16; omega),
              Function.update_of_ne (by clear * - hFrame16; omega),
              Function.update_of_ne (by clear * - hFrame16; omega)]
            rw [hMemAbove _ (by clear * -; omega), hPost2_mem]; unfold memCopyRange
            by_cases hin : stP.hp ≤ a ∧ a < stP.hp + nw
            · have hcond : vmBase + layout.frameBase + stP.hp ≤ vmBase + layout.frameBase + a ∧
                  vmBase + layout.frameBase + a < vmBase + layout.frameBase + stP.hp + nw := by clear * - hin; omega
              simp only [hcond, and_self, ↓reduceIte]
              have hidx : 1 + (vmBase + layout.frameBase + a - (vmBase + layout.frameBase + stP.hp)) =
                  0 + ((a - stP.hp) + 1) := by clear * - hin; omega
              rw [hidx, hMem0]
              have hget1 := writeWords_get_in cSnap.data.mem 0 (bs₂.length :: packBits w bs₂)
                (i := (a - stP.hp) + 1) (by simp [hWsLen]; clear * - hin; omega)
              rw [hget1]
              have hget2 := writeWords_get_in stP.mem stP.hp (packBits w bs₂)
                (i := a - stP.hp) (by rw [hWsLen]; clear * - hin; omega)
              rw [show stP.hp + (a - stP.hp) = a by clear * - hin; omega] at hget2
              rw [hget2]; rfl
            · have hcond : ¬ (vmBase + layout.frameBase + stP.hp ≤ vmBase + layout.frameBase + a ∧
                  vmBase + layout.frameBase + a < vmBase + layout.frameBase + stP.hp + nw) := by clear * - hin; omega
              simp only [hcond, ↓reduceIte]
              rw [hm0_above _ (by clear * - hBkIn hBkVm; omega), hRelSnap.dataMem a]
              exact (writeWords_get_out stP.mem stP.hp (packBits w bs₂) (by rw [hWsLen]; clear * - hin; omega)).symm
      bank0Mem := fun a ha => by
        rw [hmem5]; simp only [mkStage2VMState]
        rw [Function.update_of_ne (by clear * - ha; omega), Function.update_of_ne (by clear * - ha; omega),
          Function.update_of_ne (by clear * - ha; omega), Function.update_of_ne (by clear * - ha; omega),
          Function.update_of_ne (by clear * - ha; omega), Function.update_of_ne (by clear * - ha; omega),
          Function.update_of_ne (by clear * - ha; omega)]
        rw [hPost4_mem]; unfold memCopyRange
        by_cases hlt : a < backupLen
        · have hfrBk : 16 + backupLen ≤ layout.frameBase := by
            have h1 := hWF.code_ge; have h2 := hWF.callStack_ge; have h3 := hWF.frame_ge
            clear * - hBkFits h1 h2 h3; omega
          simp only [show 0 ≤ a ∧ a < 0 + backupLen by clear * - hlt; omega, and_self, ↓reduceIte]
          have hidx : vmBase + 16 + (a - 0) = vmBase + 16 + a := by clear * -; omega
          rw [hidx, hPost2_mem]
          simp only [memCopyRange, show ¬ (vmBase + layout.frameBase + stP.hp ≤ vmBase + 16 + a ∧
            vmBase + 16 + a < vmBase + layout.frameBase + stP.hp + nw) by clear * - hlt hfrBk; omega, ↓reduceIte]
          rw [hm0_above (vmBase + 16 + a) (by clear * - hBkIn hBkVm; omega), hBkSnap a hlt]
        · simp only [show ¬ (0 ≤ a ∧ a < 0 + backupLen) by clear * - hlt; omega, ↓reduceIte]
          rw [hPost2_mem]; unfold memCopyRange
          simp only [show ¬ (vmBase + layout.frameBase + stP.hp ≤ a ∧
            a < vmBase + layout.frameBase + stP.hp + nw) by clear * - ha; omega, ↓reduceIte]
          rw [hm0_above a (by clear * - hlt hBkIn; omega), hRelSnap.bank0Mem a ha]
      queriesEq := by rw [hq5]; rfl }

theorem stage2Prelude_spec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : Nat} (hr : 16 ≤ r) {w vmBase : Nat} (hw64 : 64 ≤ w) {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} {layout : VMLayout} {prog : VMProg}
    (fn2Id fp₀ backupLen : Nat) (stP : VMState) (bs₂ : List Bool)
    (hWF : layout.WellFormed prog)
    (hBlk : BlockAt p o (stage2Prelude hr w vmBase layout fn2Id fp₀ backupLen o))
    (hBkFits : 16 + backupLen ≤ layout.fnTableBase)
    (hBkIn : wordsFor w bs₂.length + 1 ≤ backupLen)
    (hBkVm : backupLen ≤ vmBase)
    (hFitFn2 : Fits w fn2Id)
    (hFitFrameHP : Fits w (vmBase + layout.frameBase + stP.hp + wordsFor w bs₂.length))
    (hFpLt : fp₀ + 2 < stP.hp)
    (hFitLen : Fits w (bs₂.length + (w - 1)))
    (cSnap c0 : RAMCfg r) (hpc0 : c0.pc = o) (hQ0 : c0.queries = 0)
    (hMem0 : c0.data.mem = writeWords cSnap.data.mem 0 (bs₂.length :: packBits w bs₂))
    (hRelSnap : VMStateRel vmBase layout prog stP cSnap)
    (hBkSnap : ∀ i < backupLen, cSnap.data.mem (vmBase + 16 + i) = stP.bank0 i) :
    ∃ cEnd : RAMCfg r, BlockSpec (spec := spec) w M p o 52
      (fun c => c = c0)
      (fun _ c' => c' = cEnd ∧
        VMStateRel vmBase layout prog (mkStage2VMState w fn2Id fp₀ stP bs₂) c' ∧
        c'.queries = 0 ∧
        (∀ i : Fin r, 16 ≤ i.val → c'.data.regs i = c0.data.regs i))
      (7 * wordsFor w bs₂.length + 7 * backupLen + 40) (fun _ => pure (some cEnd)) := by
  have hwPos : 0 < w := by clear * - hw64; omega
  have hw2 : 2 ≤ w := by clear * - hw64; omega
  let nw := wordsFor w bs₂.length
  have hWsLen : (packBits w bs₂).length = nw := packBits_length hwPos bs₂
  have hFrame16 : 16 ≤ layout.frameBase := by
    have h1 := hWF.fnTable_ge; have h2 := hWF.code_ge; have h3 := hWF.callStack_ge; have h4 := hWF.frame_ge
    clear * - h1 h2 h3 h4; omega
  have hFitsW : Fits w w := by unfold Fits; have h := Nat.lt_two_pow_self (n := w); clear * - h; omega
  have hFits0 : Fits w 0 := fits_le (Nat.zero_le _) hFitsW
  have hFits1 : Fits w 1 := fits_le (by clear * - hw64; omega) hFitsW
  have hFitsW1 : Fits w (w - 1) := fits_le (Nat.sub_le _ _) hFitsW
  have hFitsDiv : Fits w ((bs₂.length + (w - 1)) / w) := fits_le (Nat.div_le_self _ _) hFitLen
  have hDivEq : (bs₂.length + (w - 1)) / w = nw := (wordsFor_eq_div hwPos).symm
  have hFitsVm : Fits w vmBase := fits_le (by clear * -; omega) hFitFrameHP
  have hFitsVm1 : Fits w (vmBase + 1) := fits_le (by clear * - hFrame16; omega) hFitFrameHP
  have hFitsVm2 : Fits w (vmBase + 2) := fits_le (by clear * - hFrame16; omega) hFitFrameHP
  have hFitsVm3 : Fits w (vmBase + 3) := fits_le (by clear * - hFrame16; omega) hFitFrameHP
  have hFitsVm9 : Fits w (vmBase + 9) := fits_le (by clear * - hFrame16; omega) hFitFrameHP
  have hFitsVm16 : Fits w (vmBase + 16) := fits_le (by clear * - hFrame16; omega) hFitFrameHP
  have hFitsBk : Fits w backupLen := fits_le (by clear * - hBkVm; omega) hFitFrameHP
  have hFitsBkEnd : Fits w (vmBase + 16 + backupLen) := by
    have h1 := hWF.code_ge; have h2 := hWF.callStack_ge; have h3 := hWF.frame_ge
    exact fits_le (by clear * - hBkFits h1 h2 h3; omega) hFitFrameHP
  have hFitsFB : Fits w (vmBase + layout.frameBase) := fits_le (by clear * -; omega) hFitFrameHP
  have hFitsDst : Fits w (vmBase + layout.frameBase + stP.hp) := fits_le (Nat.le_add_right _ _) hFitFrameHP
  have hFitsFp0 : Fits w fp₀ := fits_le (by clear * - hFpLt; omega) hFitFrameHP
  have hFitsHp1 : Fits w (stP.hp + nw) := fits_le (by clear * -; omega) hFitFrameHP
  have hFitsR1Addr : Fits w (vmBase + layout.frameBase + fp₀ + 1) := fits_le (by clear * - hFpLt; omega) hFitFrameHP
  have hFitsR2Addr : Fits w (vmBase + layout.frameBase + fp₀ + 2) := fits_le (by clear * - hFpLt; omega) hFitFrameHP
  have hm0_0 : c0.data.mem 0 = bs₂.length := by
    rw [hMem0]; exact writeWords_get_in cSnap.data.mem 0 (bs₂.length :: packBits w bs₂) (i := 0) (by simp)
  have hm0_above : ∀ a, nw + 1 ≤ a → c0.data.mem a = cSnap.data.mem a := by
    intro a ha; rw [hMem0]
    exact writeWords_get_out cSnap.data.mem 0 (bs₂.length :: packBits w bs₂) (by simp [hWsLen]; clear * - ha; omega)
  have hm0_hp : c0.data.mem (vmBase + 3) = stP.hp := by
    rw [hm0_above (vmBase + 3) (by dsimp only [nw]; clear * - hBkIn hBkVm; omega), hRelSnap.hp]
  let r0 := vmReg hr 0 (by decide);  let r1 := vmReg hr 1 (by decide)
  let r2 := vmReg hr 2 (by decide);  let r3 := vmReg hr 3 (by decide)
  let r4 := vmReg hr 4 (by decide);  let r5 := vmReg hr 5 (by decide)
  let r6 := vmReg hr 6 (by decide);  let r7 := vmReg hr 7 (by decide)
  let r8 := vmReg hr 8 (by decide)
  let blk1 : RAMProgram r :=
    [ .const r0 0, .load r1 r0, .const r2 (w - 1), .bin .add r8 r1 r2,
      .const r2 w, .bin .div r8 r8 r2, .const r0 (vmBase + 3), .load r3 r0,
      .const r4 (vmBase + layout.frameBase), .bin .add r6 r4 r3, .const r7 1 ]
  let blk3 : RAMProgram r :=
    [ .copy r5 r8, .const r6 0, .const r7 (vmBase + 16), .const r8 backupLen ]
  let blk5 : RAMProgram r :=
    [ .const r0 (vmBase + 0), .const r2 fn2Id, .store r0 r2,
      .const r0 (vmBase + 1), .const r2 0, .store r0 r2,
      .const r0 (vmBase + 2), .const r2 fp₀, .store r0 r2,
      .const r0 (vmBase + 3), .bin .add r2 r3 r5, .store r0 r2,
      .const r0 (vmBase + 9), .const r2 0, .store r0 r2,
      .const r0 (vmBase + layout.frameBase + fp₀ + 1), .store r0 r3,
      .const r0 (vmBase + layout.frameBase + fp₀ + 2), .store r0 r1 ]
  have hBlk1 : BlockAt p o blk1 := hBlk.left.left.left.left
  have hBlkC1 : BlockAt p (o + 11) (copyFwdProg hr (o + 11)) := by
    have h := hBlk.left.left.left.right
    simpa [List.length_cons, List.length_nil] using h
  have hBlk3 : BlockAt p (o + 20) blk3 := by
    have h := hBlk.left.left.right
    simp only [List.length_append, copyFwdProg_length, List.length_cons, List.length_nil] at h
    simpa [blk3, Nat.add_assoc] using h
  have hBlkC2 : BlockAt p (o + 24) (copyFwdProg hr (o + 24)) := by
    have h := hBlk.left.right
    simp only [List.length_append, copyFwdProg_length, List.length_cons, List.length_nil] at h
    simpa [Nat.add_assoc] using h
  have hBlk5 : BlockAt p (o + 33) blk5 := by
    have h := hBlk.right
    simp only [List.length_append, copyFwdProg_length, List.length_cons, List.length_nil] at h
    simpa [blk5, Nat.add_assoc] using h
  -- Step 1: blk1 (11 insns)
  have hExec1 : ∃ c1, straightExec w blk1 c0 = some c1 ∧
      c1.pc = o + 11 ∧ c1.data.mem = c0.data.mem ∧ c1.queries = 0 ∧
      c1.data.regs r1 = bs₂.length ∧ c1.data.regs r3 = stP.hp ∧
      c1.data.regs r6 = vmBase + layout.frameBase + stP.hp ∧
      c1.data.regs r7 = 1 ∧ c1.data.regs r8 = nw ∧
      (∀ i : Fin r, 16 ≤ i.val → c1.data.regs i = c0.data.regs i) := by
    have hE : ∃ c1, straightExec w blk1 c0 = some c1 := by
      simp [blk1, straightExec, straightStep, adv, RAMData.set, RAMBinOp.eval,
        r0, r1, r2, r3, r4, r6, r7, r8, vmReg,
        hFits0, hFits1, hFitsW1, hFitsW, hFitsVm3, hFitsFB, hFitsDst,
        hm0_0, hm0_hp, hFitLen, hFitsDiv]
    obtain ⟨c1, hc1⟩ := hE
    have hEq : c1 = _ := Option.some.inj (by
      simpa [blk1, straightExec, straightStep, adv, RAMData.set, RAMBinOp.eval,
        r0, r1, r2, r3, r4, r6, r7, r8, vmReg,
        hFits0, hFits1, hFitsW1, hFitsW, hFitsVm3, hFitsFB, hFitsDst,
        hm0_0, hm0_hp, hFitLen, hFitsDiv] using hc1.symm)
    refine ⟨c1, hc1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEq]; simp [hpc0]
    · rw [hEq]
    · rw [hEq]; exact hQ0
    · rw [hEq]; simp [r1, vmReg]
    · rw [hEq]; simp [r3, vmReg]
    · rw [hEq]; simp [r6, vmReg]
    · rw [hEq]; simp [r7, vmReg]
    · rw [hEq]; simp [r8, vmReg, hDivEq]
    · intro i hi; rw [hEq]; dsimp only
      repeat rw [update_fin_lt16 (by simp) hi]
  obtain ⟨c1, hE1, hpc1, hm1, hq1, hr1_1, hr3_1, hr6_1, hr7_1, hr8_1, hregs1⟩ := hExec1
  have hS1 := straightExec_blockSpec (spec := spec) (w := w) (M := M) o blk1 c0 c1 hBlk1 hpc0 hE1
  -- Step 2: copyFwdProg Stage-2 input to heap (9 insns, 7*nw + 3 steps)
  obtain ⟨gC1, hC1⟩ := copyFwdProg_spec (spec := spec) hr hw2 (M := M) hBlkC1
    c1.data.mem c1.data.regs (vmBase + layout.frameBase + stP.hp) 1 nw
    hFitFrameHP (fits_le (by dsimp only [nw]; clear * - hBkIn hBkVm; omega) hFitFrameHP)
    (Or.inr (by dsimp only [nw]; clear * - hBkIn hBkVm; omega))
  let c2 := gC1 c1
  have hC1' : BlockSpec (spec := spec) w M p (o + 11) 9
      (fun c => c = c1) (fun _ c' => c' = c2) (7 * nw + 3) (fun _ => pure (some c2)) :=
    (hC1.mono
      (by rintro c ⟨hpc, rfl⟩; exact ⟨hpc, rfl, rfl, hr6_1, hr7_1, hr8_1⟩)
      (by rintro c c' ⟨_, rfl⟩ ⟨hpc', hEq, _⟩; exact ⟨hpc', hEq⟩) le_rfl).congr_f
      (by rintro c ⟨_, rfl⟩; rfl)
  have hPost2 : c2.pc = o + 20 ∧
      c2.data.mem = memCopyRange c0.data.mem c0.data.mem (vmBase + layout.frameBase + stP.hp) 1 nw ∧
      c2.queries = 0 ∧
      c2.data.regs r1 = bs₂.length ∧ c2.data.regs r3 = stP.hp ∧ c2.data.regs r8 = nw ∧
      (∀ i : Fin r, 16 ≤ i.val → c2.data.regs i = c0.data.regs i) := by
    have hP := hC1.post c1 ⟨hpc1, rfl, rfl, hr6_1, hr7_1, hr8_1⟩ c2 (by simp [c2])
    rcases hP.1 with ⟨hpc2, _, hmem2, hq2, hregs2⟩
    refine ⟨by clear * - hpc2; omega, hm1 ▸ hmem2, hq1 ▸ hq2, ?_, ?_, ?_, ?_⟩
    · rw [hregs2 r1 (Or.inl (by simp [r1, vmReg])), hr1_1]
    · rw [hregs2 r3 (Or.inl (by simp [r3, vmReg])), hr3_1]
    · rw [hregs2 r8 (Or.inl (by simp [r8, vmReg])), hr8_1]
    · intro i hi; rw [hregs2 i (Or.inr (by clear * - hi; omega)), hregs1 i hi]
  -- Step 3: blk3 (4 insns)
  have hExec3 : ∃ c3, straightExec w blk3 c2 = some c3 ∧
      c3.pc = o + 24 ∧ c3.data.mem = c2.data.mem ∧ c3.queries = 0 ∧
      c3.data.regs r1 = bs₂.length ∧ c3.data.regs r3 = stP.hp ∧ c3.data.regs r5 = nw ∧
      c3.data.regs r6 = 0 ∧ c3.data.regs r7 = vmBase + 16 ∧ c3.data.regs r8 = backupLen ∧
      (∀ i : Fin r, 16 ≤ i.val → c3.data.regs i = c0.data.regs i) := by
    have hr1_2 := hPost2.2.2.2.1; have hr3_2 := hPost2.2.2.2.2.1; have hr8_2 := hPost2.2.2.2.2.2.1
    simp only [r1, r3, r8, vmReg] at hr1_2 hr3_2 hr8_2
    have hE : ∃ c3, straightExec w blk3 c2 = some c3 := by
      simp [blk3, straightExec, straightStep, adv, RAMData.set, r5, r6, r7, r8, vmReg,
        hFits0, hFitsVm16, hFitsBk]
    obtain ⟨c3, hc3⟩ := hE
    have hEq : c3 = _ := Option.some.inj (by
      simpa [blk3, straightExec, straightStep, adv, RAMData.set, r5, r6, r7, r8, vmReg,
        hFits0, hFitsVm16, hFitsBk] using hc3.symm)
    refine ⟨c3, hc3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEq]; simp [hPost2.1]
    · rw [hEq]
    · rw [hEq]; exact hPost2.2.2.1
    · rw [hEq]; simp [r1, vmReg, hr1_2]
    · rw [hEq]; simp [r3, vmReg, hr3_2]
    · rw [hEq]; simp [r5, vmReg, hr8_2]
    · rw [hEq]; simp [r6, vmReg]
    · rw [hEq]; simp [r7, vmReg]
    · rw [hEq]; simp [r8, vmReg]
    · intro i hi; rw [hEq]; dsimp only
      repeat rw [update_fin_lt16 (by simp) hi]
      exact hPost2.2.2.2.2.2.2 i hi
  obtain ⟨c3, hE3, hpc3, hm3, hq3, hr1_3, hr3_3, hr5_3, hr6_3, hr7_3, hr8_3, hregs3⟩ := hExec3
  have hS3 := straightExec_blockSpec (spec := spec) (w := w) (M := M) (o + 20) blk3 c2 c3 hBlk3 hPost2.1 hE3
  -- Step 4: copyFwdProg restore Bank 0 [0..backupLen) from [vmBase+16..) (9 insns, 7*backupLen + 3 steps)
  obtain ⟨gC2, hC2⟩ := copyFwdProg_spec (spec := spec) hr hw2 (M := M) hBlkC2
    c3.data.mem c3.data.regs 0 (vmBase + 16) backupLen
    (by simpa using hFitsBk) hFitsBkEnd (Or.inl (by clear * - hBkVm; omega))
  let c4 := gC2 c3
  have hC2' : BlockSpec (spec := spec) w M p (o + 24) 9
      (fun c => c = c3) (fun _ c' => c' = c4) (7 * backupLen + 3) (fun _ => pure (some c4)) :=
    (hC2.mono
      (by rintro c ⟨hpc, rfl⟩; exact ⟨hpc, rfl, rfl, hr6_3, hr7_3, hr8_3⟩)
      (by rintro c c' ⟨_, rfl⟩ ⟨hpc', hEq, _⟩; exact ⟨hpc', hEq⟩) le_rfl).congr_f
      (by rintro c ⟨_, rfl⟩; rfl)
  have hPost4 : c4.pc = o + 33 ∧
      c4.data.mem = memCopyRange c2.data.mem c2.data.mem 0 (vmBase + 16) backupLen ∧
      c4.queries = 0 ∧
      c4.data.regs r1 = bs₂.length ∧ c4.data.regs r3 = stP.hp ∧ c4.data.regs r5 = nw ∧
      (∀ i : Fin r, 16 ≤ i.val → c4.data.regs i = c0.data.regs i) := by
    have hP := hC2.post c3 ⟨hpc3, rfl, rfl, hr6_3, hr7_3, hr8_3⟩ c4 (by simp [c4])
    rcases hP.1 with ⟨hpc4, _, hmem4, hq4, hregs4⟩
    refine ⟨by clear * - hpc4; omega, hm3 ▸ hmem4, hq3 ▸ hq4, ?_, ?_, ?_, ?_⟩
    · rw [hregs4 r1 (Or.inl (by simp [r1, vmReg])), hr1_3]
    · rw [hregs4 r3 (Or.inl (by simp [r3, vmReg])), hr3_3]
    · rw [hregs4 r5 (Or.inl (by simp [r5, vmReg])), hr5_3]
    · intro i hi; rw [hregs4 i (Or.inr (by clear * - hi; omega)), hregs3 i hi]
  -- Step 5: blk5 (19 insns)
  have hExec5 : ∃ c5, straightExec w blk5 c4 = some c5 ∧
      c5.pc = o + 52 ∧ c5.queries = 0 ∧
      c5.data.mem = Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update c4.data.mem (vmBase + 0) fn2Id)
                  (vmBase + 1) 0)
                (vmBase + 2) fp₀)
              (vmBase + 3) (stP.hp + nw))
            (vmBase + 9) 0)
          (vmBase + layout.frameBase + fp₀ + 1) stP.hp)
        (vmBase + layout.frameBase + fp₀ + 2) bs₂.length ∧
      (∀ i : Fin r, 16 ≤ i.val → c5.data.regs i = c0.data.regs i) := by
    have hr1_4 := hPost4.2.2.2.1; have hr3_4 := hPost4.2.2.2.2.1; have hr5_4 := hPost4.2.2.2.2.2.1
    simp only [r1, r3, r5, vmReg] at hr1_4 hr3_4 hr5_4
    have hE : ∃ c5, straightExec w blk5 c4 = some c5 := by
      simp [blk5, straightExec, straightStep, adv, RAMData.set, RAMBinOp.eval,
        r0, r1, r2, r3, r5, vmReg,
        hFitsVm, hFitFn2, hFitsVm1, hFits0, hFitsVm2, hFitsFp0, hFitsVm3, hFitsHp1,
        hFitsVm9, hFitsR1Addr, hFitsR2Addr, hr3_4, hr5_4]
    obtain ⟨c5, hc5⟩ := hE
    have hEq : c5 = _ := Option.some.inj (by
      simpa [blk5, straightExec, straightStep, adv, RAMData.set, RAMBinOp.eval,
        r0, r1, r2, r3, r5, vmReg,
        hFitsVm, hFitFn2, hFitsVm1, hFits0, hFitsVm2, hFitsFp0, hFitsVm3, hFitsHp1,
        hFitsVm9, hFitsR1Addr, hFitsR2Addr, hr3_4, hr5_4] using hc5.symm)
    refine ⟨c5, hc5, ?_, ?_, ?_, ?_⟩
    · rw [hEq]; simp [hPost4.1]
    · rw [hEq]; exact hPost4.2.2.1
    · rw [hEq]; simp [hr1_4]
    · intro i hi; rw [hEq]; dsimp only
      repeat rw [update_fin_lt16 (by simp) hi]
      exact hPost4.2.2.2.2.2.2 i hi
  obtain ⟨c5, hE5, hpc5, hq5, hmem5, hregs5⟩ := hExec5
  have hS5 := straightExec_blockSpec (spec := spec) (w := w) (M := M) (o + 33) blk5 c4 c5 hBlk5 hPost4.1 hE5
  -- Chain all 5 BlockSpecs
  have hS12 := blockSpec_seqDet (fA := fun _ => c1) (fB := fun _ => c2)
    (show BlockSpec (spec := spec) w M p o 11 (fun c => c = c0) (fun _ c' => c' = c1) 11
      (fun _ => pure (some c1)) from by simpa [blk1] using hS1)
    hC1' (fun _ _ _ _ => rfl)
  have hS123 := blockSpec_seqDet (fA := fun _ => c2) (fB := fun _ => c3) hS12
    (show BlockSpec (spec := spec) w M p (o + (11 + 9)) 4 (fun c => c = c2) (fun _ c' => c' = c3) 4
      (fun _ => pure (some c3)) from by simpa [blk3, Nat.add_assoc] using hS3)
    (fun _ _ _ _ => rfl)
  have hS1234 := blockSpec_seqDet (fA := fun _ => c3) (fB := fun _ => c4) hS123
    (show BlockSpec (spec := spec) w M p (o + (11 + 9 + 4)) 9 (fun c => c = c3) (fun _ c' => c' = c4)
      (7 * backupLen + 3) (fun _ => pure (some c4)) from by simpa [Nat.add_assoc] using hC2')
    (fun _ _ _ _ => rfl)
  have hS12345 := blockSpec_seqDet (fA := fun _ => c4) (fB := fun _ => c5) hS1234
    (show BlockSpec (spec := spec) w M p (o + (11 + 9 + 4 + 9)) 19 (fun c => c = c4) (fun _ c' => c' = c5) 19
      (fun _ => pure (some c5)) from by simpa [blk5, Nat.add_assoc] using hS5)
    (fun _ _ _ _ => rfl)
  have hRel5 := stage2Prelude_vmStateRel fn2Id fp₀ backupLen stP bs₂ hWF hFrame16 hWsLen
    hBkFits hBkIn hBkVm hMem0 hRelSnap hBkSnap hm0_above hPost2.2.1 hPost4.2.1 hmem5 hq5
  refine ⟨c5, hS12345.mono (fun _ h => h) ?_ (by dsimp only [nw]; clear * -; omega)⟩
  rintro _ c' ⟨_, rfl⟩ ⟨hpc', rfl⟩
  exact ⟨hpc', rfl, hRel5, hq5, hregs5⟩

/-! ## 3. Bank-0 Adversary Coroutine Bridge (`bank0CoroRefines_of_gameAdv`) -/

/-- Coroutine state of a Bank-0 word-RAM adversary `pA`, carrying its `ramRunHaltsAt`,
`ramCanonQueriesWhere`, and `Fits` data invariants so every resumed burst automatically satisfies
`AdvBurstSafe`, `cA.pc < pA.length`, `cA.time ≤ T_A`, canonical query length `≤ n`, and word-fitting
registers and Bank-0 memory. -/
structure AdvRunSt {ιG : Type} (G : OracleSpec ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {rA : Nat} (addrBound w n T_A Q_A SpA : Nat) (pA : RAMProgram rA)
    (ansBG : G.Domain → Nat) where
  cA : RAMCfg rA
  fuelA : Nat
  hHalts : ramRunHaltsAt G w pA T_A Q_A SpA ansBG (fun s => ∀ a ∈ s, a < addrBound)
    (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA cA
  hCanon : ramCanonQueriesWhere G w
    (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
    pA T_A ansBG fuelA cA
  hFits : (∀ i : Fin rA, Fits w (cA.data.regs i)) ∧ (∀ a : Nat, Fits w (cA.data.mem a))

/-- Any `ramRunHaltsAt` certificate forces `cA.pc < pA.length`. -/
theorem ramRunHaltsAt_pc_lt {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {rA : Nat} {w maxTime Q S : Nat} {pA : RAMProgram rA}
    {ansB : G.Domain → Nat} {memOK : Finset Nat → Prop}
    {post : List Bool → RAMSnapshot rA → Prop} {fuel : Nat} {cA : RAMCfg rA}
    (h : ramRunHaltsAt G w pA maxTime Q S ansB memOK post fuel cA) :
    cA.pc < pA.length := by
  cases fuel with
  | zero => exact False.elim h
  | succ f' =>
      rcases h with ⟨_, _, _, _, _, hStep⟩
      by_contra hge
      have hnone : pA[cA.pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
      have hflt : RAMStep.fault ∈ supportAnsAt (spec := G) ansB
          (ramStepWithin (spec := G) w RAMMacros.none maxTime pA cA) := by
        unfold supportAnsAt
        rw [simulateQ_restrictAnsAt_ramStepWithin ansB w RAMMacros.none maxTime pA cA]
        simp [ramStepWithin, hnone]
      exact hStep .fault hflt

/-- Build the post-query `RAMCfg` for `pA` after writing `b0'` and `ansLen`. -/
@[expose] def advResumeCfg {rA : Nat} (w : Nat)
    (ptr len out outLen : Fin rA) (cA' : RAMCfg rA)
    (b0' : Nat → Nat) (ansLen : Nat) : RAMCfg rA :=
  let a := cA'.data.regs ptr
  let nw := wordsFor w (cA'.data.regs len)
  let o := cA'.data.regs out
  let nwA := wordsFor w ansLen
  { pc := cA'.pc + 1
    data := ⟨Function.update cA'.data.regs outLen ansLen, b0'⟩
    time := cA'.time + 1 + nw + nwA
    queries := cA'.queries + 1
    touched := cA'.touched ∪ Finset.Ico a (a + nw) ∪ Finset.Ico o (o + nwA) }

/-- Resume a Bank-0 adversary `pA` past a `.query ptr len out outLen` instruction after the VM
writes the answer words into Bank 0 `b0'` and provides `ansLen`. -/
@[expose] noncomputable def advResumeFn {ιG : Type} (G : OracleSpec ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {rA : Nat} (addrBound w n T_A Q_A SpA : Nat) (pA : RAMProgram rA)
    (ansBG : G.Domain → Nat)
    (ptr len out outLen : Fin rA) (cA' : RAMCfg rA) (fuelA' : Nat)
    (b0' : Nat → Nat) (ansLen : Nat) :
    Option (AdvRunSt G addrBound w n T_A Q_A SpA pA ansBG) :=
  let o := cA'.data.regs out
  let nwA := wordsFor w ansLen
  let cA'' := advResumeCfg w ptr len out outLen cA' b0' ansLen
  letI := Classical.propDecidable
  if h : Fits w ansLen ∧ Fits w (o + nwA) ∧
      ramRunHaltsAt G w pA T_A Q_A SpA ansBG (fun s => ∀ a ∈ s, a < addrBound)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (fuelA' - 1) cA'' ∧
      ramCanonQueriesWhere G w
        (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
        pA T_A ansBG (fuelA' - 1) cA'' ∧
      ((∀ i : Fin rA, Fits w (cA''.data.regs i)) ∧ (∀ a : Nat, Fits w (cA''.data.mem a))) then
    some ⟨cA'', fuelA' - 1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  else none

/-- Convert an `AdvYield` from `advRunUntilYield` into a `Bank0YieldOp` for a `Bool` adversary
(clamping halt output length to `1` bit). -/
@[expose] noncomputable def advYieldToOp {ιG : Type} (G : OracleSpec ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {rA : Nat} (addrBound w n T_A Q_A SpA : Nat) (pA : RAMProgram rA)
    (ansBG : G.Domain → Nat) (fuelA : Nat) (cA : RAMCfg rA) :
    AdvYield rA → Option (Bank0YieldOp (AdvRunSt G addrBound w n T_A Q_A SpA pA ansBG))
  | .query siteIdx ptr len out outLen cA' _ =>
      some (.query (siteIdx + 1) (cA'.data.regs ptr) (cA'.data.regs len) (cA'.data.regs out)
        cA'.data.mem (advResumeFn G addrBound w n T_A Q_A SpA pA ansBG ptr len out outLen cA'
          (fuelA - (cA'.time - cA.time))))
  | .halt ptr _ cA' _ =>
      some (.halt (cA'.data.regs ptr) 1 cA'.data.mem)
  | .fault => none

/-- Pure-`unifSpec` burst stepper for a Bank-0 word-RAM adversary `pA`. -/
@[expose] noncomputable def advBurst {ιG : Type} (G : OracleSpec ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {rA : Nat} (addrBound w n T_A Q_A SpA : Nat) (pA : RAMProgram rA)
    (ansBG : G.Domain → Nat)
    (st : AdvRunSt G addrBound w n T_A Q_A SpA pA ansBG) :
    OracleComp unifSpec (Option (Bank0YieldOp (AdvRunSt G addrBound w n T_A Q_A SpA pA ansBG))) :=
  (advYieldToOp G addrBound w n T_A Q_A SpA pA ansBG st.fuelA st.cA) <$>
    advRunUntilYield w pA T_A st.fuelA st.cA ∅

/-- Decode the `Bool` result from a `ramRunWithin` outcome (matching `evalOracleRAM`). -/
@[expose] def decodeRAMBool {rA : Nat} (dOut : Bool) : Option (List Bool × RAMCfg rA) → Bool
  | some (bs, _) => match BitCodec.decode (α := Bool) bs with | some (b, _) => b | none => dOut
  | none => dOut

/-- `Bool` trailing-bit clamp: if `decode (unpackWords w m ptr len) = some (b, rem)`, then
reading `1` bit at `ptr` yields `ValUnpacked w m ptr 1 b`. -/
private theorem valUnpacked_bool_one_of_decode {w ptr len : Nat} {m : Nat → Nat}
    {b : Bool} {rem : List Bool} (hw : 0 < w)
    (hDec : BitCodec.decode (α := Bool) (unpackWords w m ptr len) = some (b, rem)) :
    ValUnpacked w m ptr 1 b := by
  have hLen : (unpackWords w m ptr len).length = len := unpackWords_length hw m ptr len
  have hLen1 : (unpackWords w m ptr 1).length = 1 := unpackWords_length hw m ptr 1
  cases hU : unpackWords w m ptr len with
  | nil => rw [hU] at hDec; simp [BitCodec.decode] at hDec
  | cons b0 rest =>
      rw [hU] at hDec
      simp only [BitCodec.decode, Option.some.injEq, Prod.mk.injEq] at hDec
      rcases hDec with ⟨rfl, _⟩
      have hPos : 0 < len := by rw [← hLen, hU]; simp
      have h0 : (unpackWords w m ptr len)[0]'(by omega) = b0 := by
        have := congrArg (fun l => l[0]?) hU; simpa [hLen, hPos] using this
      have h1 : (unpackWords w m ptr 1)[0]'(by omega) = b0 := by
        rw [unpackWords_getElem_zero hw m ptr 1 Nat.zero_lt_one,
          ← unpackWords_getElem_zero hw m ptr len hPos, h0]
      cases hU1 : unpackWords w m ptr 1 with
      | nil => rw [hU1] at hLen1; simp at hLen1
      | cons b1 tl =>
          cases tl with
          | cons _ _ => rw [hU1] at hLen1; simp at hLen1
          | nil =>
              have hb : b1 = b0 := by
                have := congrArg (fun l => l[0]?) hU1; simpa [hLen1, h1] using this.symm
              subst hb
              exact ⟨by simp [BitCodec.encode], by simpa [BitCodec.encode] using hU1⟩

/-- Structural lemma: `splitBurst t = pure (.halt x)` implies `t = .pure x`. -/
private theorem eq_pure_of_splitBurst_halt {ιG : Type} {G : OracleSpec ιG} {α : Type}
    {t : OracleComp (unifSpec + G) α} {x : α} (h : splitBurst t = pure (.halt x)) :
    t = pure x := by
  cases t with
  | pure y =>
      simp only [splitBurst] at h
      have h1 : CompYield.halt (G := G) y = .halt x := by injection h
      injection h1 with h2; subst h2; rfl
  | queryBind q k =>
      cases q with
      | inl u =>
          change (.queryBind u (fun v => splitBurst (k v)) : OracleComp unifSpec _) = .pure (.halt x) at h
          cases h
      | inr q' =>
          simp only [splitBurst] at h
          have h1 : CompYield.query (G := G) q' k = .halt x := by injection h
          cases h1

/-- Structural lemma: `splitBurst t = pure (.query q k)` implies `t = .queryBind (.inr q) k`. -/
private theorem eq_queryBind_of_splitBurst_query {ιG : Type} {G : OracleSpec ιG} {α : Type}
    {t : OracleComp (unifSpec + G) α} {q : G.Domain} {k : G.Range q → OracleComp (unifSpec + G) α}
    (h : splitBurst t = pure (.query q k)) :
    t = .queryBind (.inr q) k := by
  cases t with
  | pure y =>
      simp only [splitBurst] at h
      have h1 : CompYield.halt (G := G) y = .query q k := by injection h
      cases h1
  | queryBind q' k' =>
      cases q' with
      | inl u =>
          change (.queryBind u (fun v => splitBurst (k' v)) : OracleComp unifSpec _) = .pure (.query q k) at h
          cases h
      | inr q'' =>
          simp only [splitBurst] at h
          have h1 : CompYield.query (G := G) q'' k' = .query q k := by injection h
          injection h1 with hq hk
          subst hq
          have : k' = k := eq_of_heq hk
          subst this; rfl

private theorem simulateQ_restrictAnsAt_inl {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {α : Type} (ansB : G.Domain → Nat) (u : unifSpec.Domain)
    (k : (unifSpec + G).Range (Sum.inl u) → OracleComp (unifSpec + G) α) :
    simulateQ (restrictAnsAt ansB) (OracleComp.queryBind (spec := unifSpec + G) (Sum.inl u) k) =
      OracleComp.queryBind (spec := unifSpec + specAnsAt G ansB) (Sum.inl u)
        (fun v => simulateQ (restrictAnsAt ansB) (k v)) := by
  rfl

private theorem simulateQ_restrictAnsAt_inr {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {α : Type} (ansB : G.Domain → Nat) (q : G.Domain)
    (k : (unifSpec + G).Range (Sum.inr q) → OracleComp (unifSpec + G) α) :
    simulateQ (restrictAnsAt ansB) (OracleComp.queryBind (spec := unifSpec + G) (Sum.inr q) k) =
      OracleComp.queryBind (spec := unifSpec + specAnsAt G ansB) (Sum.inr q)
        (fun a : (specAnsAt G ansB).Range q => simulateQ (restrictAnsAt ansB) (k a.val)) := by
  change (Subtype.val <$> (query (spec := unifSpec + specAnsAt G ansB) (Sum.inr q) :
    OracleComp (unifSpec + specAnsAt G ansB) ((specAnsAt G ansB).Range q))) >>=
    (fun a => simulateQ (restrictAnsAt ansB) (k a)) = _
  rw [map_eq_bind_pure_comp, bind_assoc]
  simp only [Function.comp_apply, pure_bind]
  rfl

/-- Core coupling lemma: if `simulateQ (ramLiftCoins G) u >>= f₁` is `eqOnAnsAt ansB` to `oa`
and every `y ∈ support u` immediately yields a `CompYield` without drawing coins, then `u` and
`splitBurst oa` admit an exact joint `unifSpec` coupling. -/
private theorem coupleMap_eqOnAnsAt {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {γ α : Type} (ansB : G.Domain → Nat) :
    ∀ (u : OracleComp unifSpec γ)
      (f₁ : γ → OracleComp (unifSpec + G) α),
      (∀ y ∈ support u, ∃ cy : CompYield G α, splitBurst (f₁ y) = pure cy) →
      ∀ (oa : OracleComp (unifSpec + G) α),
      eqOnAnsAt ansB (simulateQ (ramLiftCoins G) u >>= f₁) oa →
      ∃ cw : OracleComp unifSpec (γ × CompYield G α),
        u = Prod.fst <$> cw ∧
        splitBurst oa = Prod.snd <$> cw ∧
        ∀ p ∈ support cw,
          match p.2 with
          | .halt x₂ => splitBurst (f₁ p.1) = pure (.halt x₂)
          | .query q₂ k₂ =>
              ∃ k₁, splitBurst (f₁ p.1) = pure (.query q₂ k₁) ∧
                ∀ a : G.Range q₂, ShortAnsAt G ansB q₂ a → eqOnAnsAt ansB (k₁ a) (k₂ a)
  | .pure y, f₁, hStep, oa, hEq => by
      obtain ⟨cy, hCy⟩ := hStep y (by simp)
      cases cy with
      | halt x₁ =>
          have hf1 : f₁ y = pure x₁ := eq_pure_of_splitBurst_halt hCy
          have hEq' : pure x₁ = simulateQ (restrictAnsAt ansB) oa := by
            simpa [eqOnAnsAt, hf1] using hEq
          cases oa with
          | pure x₂ =>
              have hP : simulateQ (restrictAnsAt ansB) (pure x₂ : OracleComp (unifSpec + G) α) = pure x₂ :=
                simulateQ_pure _ _
              change pure x₁ = simulateQ (restrictAnsAt ansB) (pure x₂) at hEq'
              rw [hP] at hEq'
              have hx : x₁ = x₂ := by injection hEq'
              subst hx
              refine ⟨pure (y, .halt x₁), by simp, by simp [splitBurst], ?_⟩
              rintro ⟨y', cy'⟩ hp
              simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hp
              rcases hp with ⟨rfl, rfl⟩; exact hCy
          | queryBind q k =>
              cases q with
              | inl u =>
                  rw [simulateQ_restrictAnsAt_inl] at hEq'; cases hEq'
              | inr q' =>
                  rw [simulateQ_restrictAnsAt_inr] at hEq'; cases hEq'
      | query q₁ k₁ =>
          have hf1 : f₁ y = .queryBind (.inr q₁) k₁ := eq_queryBind_of_splitBurst_query hCy
          have hEq' : OracleComp.queryBind (spec := unifSpec + specAnsAt G ansB) (Sum.inr q₁)
                (fun a : (specAnsAt G ansB).Range q₁ => simulateQ (restrictAnsAt ansB) (k₁ a.val)) =
              simulateQ (restrictAnsAt ansB) oa := by
            have hL : simulateQ (restrictAnsAt ansB) (simulateQ (ramLiftCoins G) (pure y) >>= f₁) =
                OracleComp.queryBind (spec := unifSpec + specAnsAt G ansB) (Sum.inr q₁)
                  (fun a : (specAnsAt G ansB).Range q₁ => simulateQ (restrictAnsAt ansB) (k₁ a.val)) := by
              rw [simulateQ_pure, pure_bind, hf1, simulateQ_restrictAnsAt_inr]
            exact hL.symm.trans hEq
          cases oa with
          | pure x₂ =>
              have hP : simulateQ (restrictAnsAt ansB) (pure x₂ : OracleComp (unifSpec + G) α) = pure x₂ :=
                simulateQ_pure _ _
              change OracleComp.queryBind (spec := unifSpec + specAnsAt G ansB) (Sum.inr q₁) _ =
                simulateQ (restrictAnsAt ansB) (pure x₂) at hEq'
              rw [hP] at hEq'; cases hEq'
          | queryBind q k =>
              cases q with
              | inl u =>
                  rw [simulateQ_restrictAnsAt_inl] at hEq'
                  injection hEq' with hq; cases hq
              | inr q₂ =>
                  rw [simulateQ_restrictAnsAt_inr] at hEq'
                  injection hEq' with hq hk
                  have hq' : q₁ = q₂ := by injection hq
                  subst hq'
                  have hk' : (fun a : (specAnsAt G ansB).Range q₁ => simulateQ (restrictAnsAt ansB) (k₁ a.val)) =
                      (fun a : (specAnsAt G ansB).Range q₁ => simulateQ (restrictAnsAt ansB) (k a.val)) :=
                    eq_of_heq hk
                  refine ⟨pure (y, .query q₁ k), by simp, by simp [splitBurst], ?_⟩
                  rintro ⟨y', cy'⟩ hp
                  simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hp
                  rcases hp with ⟨rfl, rfl⟩
                  refine ⟨k₁, hCy, fun a ha => ?_⟩
                  exact congrFun hk' ⟨a, ha⟩
  | .queryBind u ku, f₁, hStep, oa, hEq => by
      have hEq' : OracleComp.queryBind (spec := unifSpec + specAnsAt G ansB) (Sum.inl u)
            (fun v => simulateQ (restrictAnsAt ansB) (simulateQ (ramLiftCoins G) (ku v) >>= f₁)) =
          simulateQ (restrictAnsAt ansB) oa := by
        have hL : simulateQ (restrictAnsAt ansB) (simulateQ (ramLiftCoins G) (.queryBind u ku) >>= f₁) =
            OracleComp.queryBind (spec := unifSpec + specAnsAt G ansB) (Sum.inl u)
              (fun v => simulateQ (restrictAnsAt ansB) (simulateQ (ramLiftCoins G) (ku v) >>= f₁)) := by
          rw [simulateQ_bind, simulateQ_restrictAnsAt_ramLiftCoins]
          change (query (spec := unifSpec + specAnsAt G ansB) (Sum.inl u) >>=
            fun v => simulateQ (ramLiftCoins (specAnsAt G ansB)) (ku v)) >>=
            (fun x => simulateQ (restrictAnsAt ansB) (f₁ x)) = _
          rw [bind_assoc]
          change OracleComp.queryBind (spec := unifSpec + specAnsAt G ansB) (Sum.inl u)
            (fun v => simulateQ (ramLiftCoins (specAnsAt G ansB)) (ku v) >>=
              fun x => simulateQ (restrictAnsAt ansB) (f₁ x)) = _
          congr 1; funext v
          rw [← simulateQ_restrictAnsAt_ramLiftCoins, ← simulateQ_bind]
        exact hL.symm.trans hEq
      cases oa with
      | pure x₂ =>
          have hP : simulateQ (restrictAnsAt ansB) (pure x₂ : OracleComp (unifSpec + G) α) = pure x₂ :=
            simulateQ_pure _ _
          change OracleComp.queryBind (spec := unifSpec + specAnsAt G ansB) (Sum.inl u) _ =
            simulateQ (restrictAnsAt ansB) (pure x₂) at hEq'
          rw [hP] at hEq'; cases hEq'
      | queryBind q k =>
          cases q with
          | inr q' =>
              rw [simulateQ_restrictAnsAt_inr] at hEq'
              injection hEq' with hq; cases hq
          | inl u' =>
              rw [simulateQ_restrictAnsAt_inl] at hEq'
              injection hEq' with hu hk
              have hu' : u = u' := by injection hu
              subst hu'
              have hk' : (fun v => simulateQ (restrictAnsAt ansB) (simulateQ (ramLiftCoins G) (ku v) >>= f₁)) =
                  (fun v => simulateQ (restrictAnsAt ansB) (k v)) := eq_of_heq hk
              have hIH : ∀ v : unifSpec.Range u,
                  ∃ cw : OracleComp unifSpec (γ × CompYield G α),
                    ku v = Prod.fst <$> cw ∧
                    splitBurst (k v) = Prod.snd <$> cw ∧
                    ∀ p ∈ support cw,
                      match p.2 with
                      | .halt x₂ => splitBurst (f₁ p.1) = pure (.halt x₂)
                      | .query q₂ k₂ =>
                          ∃ k₁, splitBurst (f₁ p.1) = pure (.query q₂ k₁) ∧
                            ∀ a : G.Range q₂, ShortAnsAt G ansB q₂ a → eqOnAnsAt ansB (k₁ a) (k₂ a) :=
                fun v => coupleMap_eqOnAnsAt ansB (ku v) f₁
                  (fun y hy => hStep y (by
                    rw [show (.queryBind u ku : OracleComp unifSpec γ) = query u >>= ku from rfl,
                      mem_support_bind_iff]
                    exact ⟨v, by simp, hy⟩))
                  (k v) (congrFun hk' v)
              let cwV := fun v => Classical.choose (hIH v)
              have hSpecV := fun v => Classical.choose_spec (hIH v)
              refine ⟨.queryBind u cwV, ?_, ?_, ?_⟩
              · change PFunctor.FreeM.liftBind u ku = PFunctor.FreeM.liftBind u (fun v => Prod.fst <$> cwV v)
                congr 1; funext v; exact (hSpecV v).1
              · rw [splitBurst]
                simp only [map_eq_bind_pure_comp]
                rw [show (OracleComp.queryBind u cwV : OracleComp unifSpec _) = query u >>= cwV from rfl,
                  bind_assoc]
                congr 1; funext v
                simpa [cwV, map_eq_bind_pure_comp] using (hSpecV v).2.1
              · intro p hp
                rw [show (.queryBind u cwV : OracleComp unifSpec _) = query u >>= cwV from rfl,
                  mem_support_bind_iff] at hp
                obtain ⟨v, _, hv⟩ := hp
                exact (hSpecV v).2.2 p hv

/-- Time monotonicity of `advRunUntilYield` (for any initial `bt`). -/
private theorem advRunUntilYield_time_le {rA : Nat} {w maxTime : Nat} {pA : RAMProgram rA} :
    ∀ {fuel : Nat} {cA : RAMCfg rA} {bt : Finset Nat} {y : AdvYield rA},
      y ∈ support (advRunUntilYield w pA maxTime fuel cA bt) →
      match y with
      | .fault => True
      | .query _ _ _ _ _ cA' _ => cA.time ≤ cA'.time
      | .halt _ _ cA' _ => cA.time ≤ cA'.time
  | 0, _, _, y, hy => by simp [advRunUntilYield] at hy; subst hy; trivial
  | fuel + 1, cA, bt, y, hy => by
      cases hp : pA[cA.pc]? with
      | none => simp [advRunUntilYield, hp] at hy; subst hy; trivial
      | some ins =>
          cases ins with
          | query _ _ _ _ => simp [advRunUntilYield, hp] at hy; subst hy; exact le_rfl
          | halt _ _ => simp [advRunUntilYield, hp] at hy; subst hy; exact le_rfl
          | «macro» _ _ _ _ _ => simp [advRunUntilYield, hp] at hy; subst hy; trivial
          | rand d s =>
              simp only [advRunUntilYield, hp] at hy
              split_ifs at hy with hTime
              · rw [mem_support_bind_iff] at hy
                obtain ⟨v, _, hy'⟩ := hy
                split_ifs at hy' with hFit
                · have hIH := advRunUntilYield_time_le hy'
                  cases y with
                  | fault => trivial
                  | query _ _ _ _ _ cA' _ => exact Nat.le_trans (Nat.le_succ _) hIH
                  | halt _ _ cA' _ => exact Nat.le_trans (Nat.le_succ _) hIH
                · simp at hy'; subst hy'; trivial
              · simp at hy; subst hy; trivial
          | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
              simp only [advRunUntilYield, hp] at hy
              split_ifs at hy with hTime
              · cases hS : Bank0Trampoline.advDetStep w _ cA with
                | none => rw [hS] at hy; simp at hy; subst hy; trivial
                | some pair =>
                    rcases pair with ⟨cA', sT⟩
                    rw [hS] at hy; dsimp only at hy
                    have ht : cA'.time = cA.time + 1 := by
                      dsimp only [Bank0Trampoline.advDetStep] at hS
                      first | (split at hS <;> cases hS <;> rfl) | (cases hS; rfl)
                    have hIH := advRunUntilYield_time_le hy
                    cases y with
                    | fault => trivial
                    | query _ _ _ _ _ cA'' _ => omega
                    | halt _ _ cA'' _ => omega
              · simp at hy; subst hy; trivial

private theorem advDetStep_time_and_ramStep {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {rA w : Nat} {pA : RAMProgram rA} {cA cA' : RAMCfg rA} {ins : RAMInstr rA} {sT : Finset Nat}
    (hp : pA[cA.pc]? = some ins) (hS : Bank0Trampoline.advDetStep w ins cA = some (cA', sT)) :
    cA'.time = cA.time + 1 ∧ ramStep (spec := spec) w RAMMacros.none pA cA = pure (.next cA') := by
  cases ins with
  | const d v =>
      simp only [Bank0Trampoline.advDetStep] at hS
      split at hS
      · rename_i hF; injection hS with h1; injection h1 with hEq _
        subst hEq; exact ⟨rfl, by simp [ramStep, hp, hF]⟩
      · cases hS
  | copy d s =>
      simp only [Bank0Trampoline.advDetStep] at hS
      injection hS with h1; injection h1 with hEq _
      subst hEq; exact ⟨rfl, by simp [ramStep, hp]⟩
  | bin f d i j =>
      simp only [Bank0Trampoline.advDetStep] at hS
      split at hS
      · rename_i hF; injection hS with h1; injection h1 with hEq _
        subst hEq; exact ⟨rfl, by simp [ramStep, hp, hF]⟩
      · cases hS
  | load d a =>
      simp only [Bank0Trampoline.advDetStep] at hS
      injection hS with h1; injection h1 with hEq _
      subst hEq; exact ⟨rfl, by simp [ramStep, hp]⟩
  | store a s =>
      simp only [Bank0Trampoline.advDetStep] at hS
      injection hS with h1; injection h1 with hEq _
      subst hEq; exact ⟨rfl, by simp [ramStep, hp]⟩
  | jump t =>
      simp only [Bank0Trampoline.advDetStep] at hS
      injection hS with h1; injection h1 with hEq _
      subst hEq; exact ⟨rfl, by simp [ramStep, hp]⟩
  | branch cnd t =>
      simp only [Bank0Trampoline.advDetStep] at hS
      injection hS with h1; injection h1 with hEq _
      subst hEq
      refine ⟨rfl, ?_⟩
      cases cnd with
      | eq i j => simp [ramStep, hp, Bank0Trampoline.condEval]
      | lt i j => simp [ramStep, hp, Bank0Trampoline.condEval]
  | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
      simp [Bank0Trampoline.advDetStep] at hS

/-- `ramCanonQueriesWhere` is preserved across `advRunUntilYield` (mirroring
`ramRunHaltsAt_advBurstSafe`). -/
private theorem ramCanonQueriesWhere_advRunUntilYield {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {rA : Nat} {addrBound w maxTime : Nat} {qBufOK : Nat → List Bool → Prop}
    {pA : RAMProgram rA} {ansB : G.Domain → Nat} :
    ∀ {fuel : Nat} {cA : RAMCfg rA} {bt : Finset Nat},
      AdvBurstSafe addrBound w pA maxTime fuel cA →
      ramCanonQueriesWhere G w qBufOK pA maxTime ansB fuel cA →
      ∀ y ∈ support (advRunUntilYield w pA maxTime fuel cA bt),
        match y with
        | .fault => False
        | .query _ _ _ _ _ cA' _ =>
            ramCanonQueriesWhere G w qBufOK pA maxTime ansB (fuel - (cA'.time - cA.time)) cA'
        | .halt _ _ cA' _ =>
            ramCanonQueriesWhere G w qBufOK pA maxTime ansB (fuel - (cA'.time - cA.time)) cA'
  | 0, cA, bt, hSafe, _ => by
      simp [AdvBurstSafe] at hSafe
  | fuel + 1, cA, bt, hSafe, hCanon => by
      intro y hy
      rcases hCanon with ⟨hHead, hCont⟩
      have hDetBranch : ∀ (ins : RAMInstr rA),
          pA[cA.pc]? = some ins →
          (∀ ptr len out outLen, ins ≠ .query ptr len out outLen) →
          (∀ ptr len, ins ≠ .halt ptr len) →
          (∀ id ptr len out outLen, ins ≠ .macro id ptr len out outLen) →
          (∀ d s, ins ≠ .rand d s) →
          match y with
          | .fault => False
          | .query _ _ _ _ _ cA' _ =>
              ramCanonQueriesWhere G w qBufOK pA maxTime ansB (fuel + 1 - (cA'.time - cA.time)) cA'
          | .halt _ _ cA' _ =>
              ramCanonQueriesWhere G w qBufOK pA maxTime ansB (fuel + 1 - (cA'.time - cA.time)) cA' := by
        intro ins hp hNQ hNH hNM hNR
        have hSafeI : cA.time + 1 ≤ maxTime ∧
            match Bank0Trampoline.advDetStep w ins cA with
            | some (c', sT) => (∀ a ∈ sT, a < addrBound) ∧ AdvBurstSafe addrBound w pA maxTime fuel c'
            | none => False := by
          cases ins with
          | query ptr len out outLen => exact absurd rfl (hNQ ptr len out outLen)
          | halt ptr len => exact absurd rfl (hNH ptr len)
          | «macro» id ptr len out outLen => exact absurd rfl (hNM id ptr len out outLen)
          | rand d s => exact absurd rfl (hNR d s)
          | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
              have hS := hSafe; simp only [AdvBurstSafe, hp] at hS; exact hS.2
        rcases hSafeI with ⟨hTime, hRest⟩
        cases hStepL : Bank0Trampoline.advDetStep w ins cA with
        | none => simp [hStepL] at hRest
        | some pair =>
            rcases pair with ⟨cA', sT⟩
            simp only [hStepL] at hRest
            rcases hRest with ⟨_, hSafe'⟩
            have hy' : y ∈ support (advRunUntilYield w pA maxTime fuel cA' (bt ∪ sT)) := by
              cases ins with
              | query ptr len out outLen => exact absurd rfl (hNQ ptr len out outLen)
              | halt ptr len => exact absurd rfl (hNH ptr len)
              | «macro» id ptr len out outLen => exact absurd rfl (hNM id ptr len out outLen)
              | rand d s => exact absurd rfl (hNR d s)
              | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
                  simpa [advRunUntilYield, hp, hTime, hStepL] using hy
            have ⟨hTime', hRamStep⟩ := advDetStep_time_and_ramStep (spec := specAnsAt G ansB) hp hStepL
            have hPreC : ramInstrPreCost w RAMMacros.none ins cA.data.regs = 1 := by
              cases ins with
              | query ptr len out outLen => exact absurd rfl (hNQ ptr len out outLen)
              | halt ptr len => exact absurd rfl (hNH ptr len)
              | «macro» id ptr len out outLen => exact absurd rfl (hNM id ptr len out outLen)
              | rand d s => exact absurd rfl (hNR d s)
              | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ => rfl
            have hStep : RAMStep.next cA' ∈ supportAnsAt (spec := G) ansB
                (ramStepWithin (spec := G) w RAMMacros.none maxTime pA cA) := by
              unfold supportAnsAt
              rw [simulateQ_restrictAnsAt_ramStepWithin ansB w RAMMacros.none maxTime pA cA]
              simp only [ramStepWithin, hp, hPreC, hTime, ↓reduceIte, hRamStep, pure_bind]
              simp [hTime', hTime]
            have hCanon' := hCont (.next cA') hStep
            have hIH := ramCanonQueriesWhere_advRunUntilYield hSafe' hCanon' y hy'
            have hTM := advRunUntilYield_time_le hy'
            cases y with
            | fault => exact hIH
            | query _ _ _ _ _ cA'' _ =>
                dsimp only at hIH hTM ⊢
                have hSub : fuel + 1 - (cA''.time - cA.time) = fuel - (cA''.time - cA'.time) := by omega
                rwa [hSub]
            | halt _ _ cA'' _ =>
                dsimp only at hIH hTM ⊢
                have hSub : fuel + 1 - (cA''.time - cA.time) = fuel - (cA''.time - cA'.time) := by omega
                rwa [hSub]
      cases hp : pA[cA.pc]? with
      | none =>
          simp [AdvBurstSafe, hp] at hSafe
      | some ins =>
          cases ins with
          | query ptr len out outLen =>
              simp only [advRunUntilYield, hp, support_pure, Set.mem_singleton_iff] at hy
              subst hy
              simpa [Nat.sub_self, Nat.sub_zero] using
                (show ramCanonQueriesWhere G w qBufOK pA maxTime ansB (fuel + 1) cA from ⟨hHead, hCont⟩)
          | halt ptr len =>
              simp only [advRunUntilYield, hp, support_pure, Set.mem_singleton_iff] at hy
              subst hy
              simpa [Nat.sub_self, Nat.sub_zero] using
                (show ramCanonQueriesWhere G w qBufOK pA maxTime ansB (fuel + 1) cA from ⟨hHead, hCont⟩)
          | «macro» _ _ _ _ _ =>
              simp [AdvBurstSafe, hp] at hSafe
          | rand d b =>
              simp only [AdvBurstSafe, hp] at hSafe
              rcases hSafe with ⟨_, hTime, hNext⟩
              simp only [advRunUntilYield, hp, hTime, ↓reduceIte, mem_support_bind_iff] at hy
              obtain ⟨v, _, hy'⟩ := hy
              have ⟨hFitV, hSafe'⟩ := hNext v
              simp only [hFitV, ↓reduceIte] at hy'
              let cA' : RAMCfg rA :=
                { pc := cA.pc + 1
                  data := cA.data.set d v.val
                  time := cA.time + 1
                  queries := cA.queries
                  touched := cA.touched }
              have hStep : RAMStep.next cA' ∈ supportAnsAt (spec := G) ansB
                  (ramStepWithin (spec := G) w RAMMacros.none maxTime pA cA) := by
                unfold supportAnsAt
                rw [simulateQ_restrictAnsAt_ramStepWithin ansB w RAMMacros.none maxTime pA cA]
                simp only [ramStepWithin, hp, ramInstrPreCost, hTime, ↓reduceIte, ramStep,
                  mem_support_bind_iff]
                refine ⟨.next cA', ?_, by simp [cA', hTime]⟩
                refine ⟨v, by simp, ?_⟩
                simp [cA', hFitV]
              have hCanon' := hCont (.next cA') hStep
              have hIH := ramCanonQueriesWhere_advRunUntilYield hSafe' hCanon' y hy'
              have hTM := advRunUntilYield_time_le hy'
              cases y with
              | fault => exact hIH
              | query _ _ _ _ _ cA'' _ =>
                  dsimp only at hIH hTM ⊢
                  have hSub : fuel + 1 - (cA''.time - cA.time) = fuel - (cA''.time - cA'.time) := by
                    simp only [cA'] at hTM ⊢; omega
                  rwa [hSub]
              | halt _ _ cA'' _ =>
                  dsimp only at hIH hTM ⊢
                  have hSub : fuel + 1 - (cA''.time - cA.time) = fuel - (cA''.time - cA'.time) := by
                    simp only [cA'] at hTM ⊢; omega
                  rwa [hSub]
          | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
              have hRes := hDetBranch _ hp (by simp) (by simp) (by simp) (by simp)
              cases y <;> exact hRes

/-- Every bit-list decodes to a natural number `< 2 ^ bs.length`. -/
private theorem bitsToNat_lt_two_pow_local : ∀ bs : List Bool, bitsToNat bs < 2 ^ bs.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
      have ih := bitsToNat_lt_two_pow_local bs
      simp only [bitsToNat, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Every packed `w`-bit word produced by `packBitsAux` fits in `w` bits. -/
private theorem packBitsAux_fits (w : Nat) :
    ∀ (fuel : Nat) (bs : List Bool), ∀ x ∈ packBitsAux w fuel bs, Fits w x
  | 0, _, _, hx => by simp [packBitsAux] at hx
  | _ + 1, [], _, hx => by simp [packBitsAux] at hx
  | fuel + 1, b :: bs, x, hx => by
      change x ∈ bitsToNat ((b :: bs).take w) :: packBitsAux w fuel ((b :: bs).drop w) at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.lt_of_lt_of_le (bitsToNat_lt_two_pow_local _)
          (Nat.pow_le_pow_right (by omega) (List.length_take_le _ _))
      · exact packBitsAux_fits w fuel _ x hx

/-- Writing `packBits w bs` into word-fitting memory preserves `∀ a, Fits w (mem a)`. -/
private theorem writeWords_packBits_fits {w : Nat} {m : Nat → Nat}
    (hm : ∀ a, Fits w (m a)) (base : Nat) (bs : List Bool) :
    ∀ a, Fits w (writeWords m base (packBits w bs) a) := by
  intro a
  unfold writeWords
  split_ifs with h
  · have hlt : a - base < (packBits w bs).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact packBitsAux_fits w (wordsFor w bs.length) bs _ (List.getElem_mem hlt)
  · exact hm a

/-- `advDetStep` preserves word-fitting registers and memory. -/
private theorem advDetStep_fits {rA w : Nat} {ins : RAMInstr rA} {c c' : RAMCfg rA} {sT : Finset Nat}
    (hRegs : ∀ i : Fin rA, Fits w (c.data.regs i)) (hMem : ∀ a : Nat, Fits w (c.data.mem a))
    (hS : Bank0Trampoline.advDetStep w ins c = some (c', sT)) :
    (∀ i : Fin rA, Fits w (c'.data.regs i)) ∧ (∀ a : Nat, Fits w (c'.data.mem a)) := by
  cases ins with
  | const d v =>
      simp only [Bank0Trampoline.advDetStep] at hS
      split at hS
      · rename_i hF; injection hS with h1; injection h1 with hEq _; subst hEq
        refine ⟨fun i => ?_, hMem⟩
        by_cases hi : i = d
        · subst hi; simpa [RAMData.set] using hF
        · simp [RAMData.set, Function.update, hi, hRegs i]
      · cases hS
  | copy d s =>
      simp only [Bank0Trampoline.advDetStep] at hS
      injection hS with h1; injection h1 with hEq _; subst hEq
      refine ⟨fun i => ?_, hMem⟩
      by_cases hi : i = d
      · subst hi; simpa [RAMData.set] using hRegs s
      · simp [RAMData.set, Function.update, hi, hRegs i]
  | bin f d i j =>
      simp only [Bank0Trampoline.advDetStep] at hS
      split at hS
      · rename_i hF; injection hS with h1; injection h1 with hEq _; subst hEq
        refine ⟨fun k => ?_, hMem⟩
        by_cases hk : k = d
        · subst hk; simpa [RAMData.set] using hF
        · simp [RAMData.set, Function.update, hk, hRegs k]
      · cases hS
  | load d a =>
      simp only [Bank0Trampoline.advDetStep] at hS
      injection hS with h1; injection h1 with hEq _; subst hEq
      refine ⟨fun k => ?_, hMem⟩
      by_cases hk : k = d
      · subst hk; simpa [RAMData.set] using hMem (c.data.regs a)
      · simp [RAMData.set, Function.update, hk, hRegs k]
  | store a s =>
      simp only [Bank0Trampoline.advDetStep] at hS
      injection hS with h1; injection h1 with hEq _; subst hEq
      refine ⟨hRegs, fun k => ?_⟩
      by_cases hk : k = c.data.regs a
      · subst hk; simpa using hRegs s
      · simp [Function.update, hk, hMem k]
  | jump t =>
      simp only [Bank0Trampoline.advDetStep] at hS
      injection hS with h1; injection h1 with hEq _; subst hEq
      exact ⟨hRegs, hMem⟩
  | branch cnd t =>
      simp only [Bank0Trampoline.advDetStep] at hS
      injection hS with h1; injection h1 with hEq _; subst hEq
      exact ⟨hRegs, hMem⟩
  | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ =>
      simp [Bank0Trampoline.advDetStep] at hS

/-- `advRunUntilYield` preserves word-fitting registers and memory on every yielded configuration. -/
private theorem advRunUntilYield_fits {rA w maxTime : Nat} {pA : RAMProgram rA} :
    ∀ {fuel : Nat} {cA : RAMCfg rA} {bt : Finset Nat},
      (∀ i : Fin rA, Fits w (cA.data.regs i)) →
      (∀ a : Nat, Fits w (cA.data.mem a)) →
      ∀ y ∈ support (advRunUntilYield w pA maxTime fuel cA bt),
        match y with
        | .fault => True
        | .query _ _ _ _ _ cA' _ =>
            (∀ i : Fin rA, Fits w (cA'.data.regs i)) ∧ (∀ a : Nat, Fits w (cA'.data.mem a))
        | .halt _ _ cA' _ =>
            (∀ i : Fin rA, Fits w (cA'.data.regs i)) ∧ (∀ a : Nat, Fits w (cA'.data.mem a))
  | 0, _, _, _, _, y, hy => by simp [advRunUntilYield] at hy; subst hy; trivial
  | fuel + 1, cA, bt, hRegs, hMem, y, hy => by
      cases hp : pA[cA.pc]? with
      | none => simp [advRunUntilYield, hp] at hy; subst hy; trivial
      | some ins =>
          cases ins with
          | query _ _ _ _ => simp [advRunUntilYield, hp] at hy; subst hy; exact ⟨hRegs, hMem⟩
          | halt _ _ => simp [advRunUntilYield, hp] at hy; subst hy; exact ⟨hRegs, hMem⟩
          | «macro» _ _ _ _ _ => simp [advRunUntilYield, hp] at hy; subst hy; trivial
          | rand d s =>
              simp only [advRunUntilYield, hp] at hy
              split_ifs at hy with hTime
              · rw [mem_support_bind_iff] at hy
                obtain ⟨v, _, hy'⟩ := hy
                split_ifs at hy' with hFitV
                · have hR' : ∀ i : Fin rA, Fits w ((cA.data.set d v.val).regs i) := by
                    intro i
                    by_cases hi : i = d
                    · subst hi; simpa [RAMData.set] using hFitV
                    · simp [RAMData.set, Function.update, hi, hRegs i]
                  exact advRunUntilYield_fits
                    (cA := ⟨cA.pc + 1, cA.data.set d v.val, cA.time + 1, cA.queries, cA.touched⟩)
                    hR' hMem y hy'
                · simp at hy'; subst hy'; trivial
              · simp at hy; subst hy; trivial
          | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
              simp only [advRunUntilYield, hp] at hy
              split_ifs at hy with hTime
              · cases hS : Bank0Trampoline.advDetStep w _ cA with
                | none => rw [hS] at hy; simp at hy; subst hy; trivial
                | some pair =>
                    rcases pair with ⟨cA', sT⟩
                    rw [hS] at hy; dsimp only at hy
                    obtain ⟨hR', hM'⟩ := advDetStep_fits hRegs hMem hS
                    exact advRunUntilYield_fits hR' hM' y hy
              · simp at hy; subst hy; trivial

/-- Inductive core of `bank0CoroRefines_of_gameAdv`: any `st : AdvRunSt` matching `oa` via
`eqOnAnsAt` witnesses `Bank0CoroRefines` for `advBurst`. -/
private theorem bank0CoroRefines_of_ramRun {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {rA : Nat} {addrBound w n T_A Q_A SpA : Nat} {pA : RAMProgram rA}
    {ansBG : G.Domain → Nat} (hLawG : LawfulBitCodec G.Domain) (dOutA : Bool)
    (hw64 : 64 ≤ w) (hFitN : Fits w (n + (w - 1))) (qRem : Nat) :
    ∀ (st : AdvRunSt G addrBound w n T_A Q_A SpA pA ansBG) (oa : OracleComp (unifSpec + G) Bool),
      Q_A - st.cA.queries ≤ qRem →
      eqOnAnsAt ansBG (decodeRAMBool dOutA <$> ramRunWithin (spec := G) w RAMMacros.none pA T_A st.fuelA st.cA) oa →
      Bank0CoroRefines w ansBG (advBurst G addrBound w n T_A Q_A SpA pA ansBG) qRem st oa
  | st, oa, hQRem, hEq => by
      rcases st with ⟨cA, fuelA, hHalts, hCanon, hFits⟩
      dsimp only at hQRem hEq
      have hwPos : 0 < w := by omega
      have hFitsW : Fits w w := by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega
      have ⟨hSafe, hYieldHalts⟩ := ramRunHaltsAt_advBurstSafe (bt := ∅) hHalts
      have hYieldCanon := ramCanonQueriesWhere_advRunUntilYield (bt := ∅) hSafe hCanon
      have hYieldPost := advRunUntilYield_post (bt := ∅) hSafe (by simp) (Finset.empty_subset _)
      have hYieldFits := advRunUntilYield_fits (maxTime := T_A) (pA := pA) (fuel := fuelA) (bt := ∅) hFits.1 hFits.2
      let u := advRunUntilYield w pA T_A fuelA cA ∅
      let f₁ : AdvYield rA → OracleComp (unifSpec + G) Bool := fun y =>
        match y with
        | .query _ _ _ _ _ cA' _ =>
            decodeRAMBool dOutA <$> ramRunWithin (spec := G) w RAMMacros.none pA T_A
              (fuelA - (cA'.time - cA.time)) cA'
        | .halt _ _ cA' _ =>
            decodeRAMBool dOutA <$> ramRunWithin (spec := G) w RAMMacros.none pA T_A
              (fuelA - (cA'.time - cA.time)) cA'
        | .fault => pure dOutA
      have hEq1 : (decodeRAMBool dOutA <$> ramRunWithin (spec := G) w RAMMacros.none pA T_A fuelA cA) =
          (simulateQ (ramLiftCoins G) u >>= f₁) := by
        rw [ramRunWithin_eq_advRunUntilYield w pA T_A fuelA cA ∅, map_eq_bind_pure_comp, bind_assoc]
        congr 1; funext y
        cases y <;> simp [f₁, decodeRAMBool, map_eq_bind_pure_comp]
      -- Analyze f₁ on every y ∈ support u
      have hYSpec : ∀ y ∈ support u,
          match y with
          | .fault => False
          | .halt ptr len cA' _ =>
              ∃ (b : Bool),
                splitBurst (f₁ y) = pure (.halt b) ∧
                ValUnpacked w cA'.data.mem (cA'.data.regs ptr) 1 b ∧
                Fits w (1 + (w - 1))
          | .query siteIdx ptr len out outLen cA' _ =>
              ∃ (q : G.Domain) (kq : G.Range q → OracleComp (unifSpec + G) Bool),
                cA'.queries < Q_A ∧
                splitBurst (f₁ y) = pure (.query q kq) ∧
                ValUnpacked w cA'.data.mem (cA'.data.regs ptr) (cA'.data.regs len) q ∧
                Fits w (cA'.data.regs len + (w - 1)) ∧
                ∀ a : G.Range q, ShortAnsAt G ansBG q a →
                  let ansBits := BitCodec.encode (⟨q, a⟩ : Σ q' : G.Domain, G.Range q')
                  ∃ aSt' : AdvRunSt G addrBound w n T_A Q_A SpA pA ansBG,
                    advResumeFn G addrBound w n T_A Q_A SpA pA ansBG ptr len out outLen cA'
                      (fuelA - (cA'.time - cA.time))
                      (writeWords cA'.data.mem (cA'.data.regs out) (packBits w ansBits)) ansBits.length =
                        some aSt' ∧
                    aSt'.cA.queries = cA'.queries + 1 ∧
                    kq a = decodeRAMBool dOutA <$>
                      ramRunWithin (spec := G) w RAMMacros.none pA T_A aSt'.fuelA aSt'.cA := by
        intro y hy
        have hYH := hYieldHalts y hy
        have hYC := hYieldCanon y hy
        have hYP := hYieldPost y hy
        have hYF := hYieldFits y hy
        cases y with
        | fault => exact hYH
        | halt ptr len cA' bt' =>
            dsimp only at hYH hYC hYP
            have hp : pA[cA'.pc]? = some (.halt ptr len) := hYP.1
            have hFuelPos : 0 < fuelA - (cA'.time - cA.time) := by
              cases hF : fuelA - (cA'.time - cA.time) with
              | zero => rw [hF] at hYH; simp [ramRunHaltsAt] at hYH
              | succ _ => omega
            obtain ⟨f', hf'⟩ := Nat.exists_eq_add_of_le' hFuelPos
            rw [hf'] at hYH
            rcases hYH with ⟨_, _, _, _, _, hStepH⟩
            have hPre : cA'.time + (1 + wordsFor w (cA'.data.regs len)) ≤ T_A := by
              by_contra hNPre
              have hFlt : RAMStep.fault ∈ supportAnsAt (spec := G) ansBG
                  (ramStepWithin (spec := G) w RAMMacros.none T_A pA cA') := by
                unfold supportAnsAt
                rw [simulateQ_restrictAnsAt_ramStepWithin ansBG w RAMMacros.none T_A pA cA']
                simp [ramStepWithin, hp, ramInstrPreCost, hNPre]
              exact hStepH .fault hFlt
            have hFitH : Fits w (cA'.data.regs ptr + wordsFor w (cA'.data.regs len)) := by
              by_contra hNF
              have hFlt : RAMStep.fault ∈ supportAnsAt (spec := G) ansBG
                  (ramStepWithin (spec := G) w RAMMacros.none T_A pA cA') := by
                unfold supportAnsAt
                rw [simulateQ_restrictAnsAt_ramStepWithin ansBG w RAMMacros.none T_A pA cA']
                simp [ramStepWithin, hp, ramInstrPreCost, hPre, ramStep, hNF]
              exact hStepH .fault hFlt
            let outBits := unpackWords w cA'.data.mem (cA'.data.regs ptr) (cA'.data.regs len)
            let cEnd : RAMCfg rA :=
              { cA' with
                time := cA'.time + 1 + wordsFor w (cA'.data.regs len)
                touched := cA'.touched ∪ Finset.Ico (cA'.data.regs ptr)
                  (cA'.data.regs ptr + wordsFor w (cA'.data.regs len)) }
            have hStepEq : ramStepWithin (spec := G) w RAMMacros.none T_A pA cA' =
                pure (.halt outBits cEnd) := by
              simp [ramStepWithin, hp, ramInstrPreCost, hPre, ramStep, hFitH,
                outBits, cEnd, Nat.add_assoc]
            have hHaltMem : RAMStep.halt outBits cEnd ∈ supportAnsAt (spec := G) ansBG
                (ramStepWithin (spec := G) w RAMMacros.none T_A pA cA') := by
              rw [hStepEq]; unfold supportAnsAt; simp
            have ⟨_, _, _, _, ⟨b, rem, hDec⟩⟩ := hStepH (.halt outBits cEnd) hHaltMem
            have hf1Eq : f₁ (.halt ptr len cA' bt') = pure b := by
              simp only [f₁, hf', ramRunWithin, hStepEq, pure_bind, map_pure, decodeRAMBool, hDec]
            exact ⟨b, by rw [hf1Eq]; rfl, valUnpacked_bool_one_of_decode hwPos hDec,
              fits_le (by omega) hFitsW⟩
        | query siteIdx ptr len out outLen cA' bt' =>
            dsimp only at hYH hYC hYP
            have hp : pA[cA'.pc]? = some (.query ptr len out outLen) := hYP.1
            have hFuelPos : 0 < fuelA - (cA'.time - cA.time) := by
              cases hF : fuelA - (cA'.time - cA.time) with
              | zero => rw [hF] at hYH; simp [ramRunHaltsAt] at hYH
              | succ _ => omega
            obtain ⟨f', hf'⟩ := Nat.exists_eq_add_of_le' hFuelPos
            rw [hf'] at hYH hYC
            rcases hYH with ⟨_, _, _, _, hPreQ, hStepH⟩
            rcases hYC with ⟨hCanonHead, hCanonCont⟩
            have hQlt : cA'.queries < Q_A := by
              have h := hPreQ
              simp only [ramQueryPreOK, hp] at h
              omega
            have hPre : cA'.time + (1 + wordsFor w (cA'.data.regs len)) ≤ T_A := by
              by_contra hNPre
              have hFlt : RAMStep.fault ∈ supportAnsAt (spec := G) ansBG
                  (ramStepWithin (spec := G) w RAMMacros.none T_A pA cA') := by
                unfold supportAnsAt
                rw [simulateQ_restrictAnsAt_ramStepWithin ansBG w RAMMacros.none T_A pA cA']
                simp [ramStepWithin, hp, ramInstrPreCost, hNPre]
              exact hStepH .fault hFlt
            have hCanonQ : cA'.data.regs len ≤ n ∧ ∃ q : G.Domain,
                unpackWords w cA'.data.mem (cA'.data.regs ptr) (cA'.data.regs len) = BitCodec.encode q := by
              rw [hp] at hCanonHead; dsimp only at hCanonHead
              exact hCanonHead (by omega)
            rcases hCanonQ with ⟨hLenLe, q, hEncQ⟩
            have hFitQ : Fits w (cA'.data.regs ptr + wordsFor w (cA'.data.regs len)) := by
              by_contra hNF
              have hFlt : RAMStep.fault ∈ supportAnsAt (spec := G) ansBG
                  (ramStepWithin (spec := G) w RAMMacros.none T_A pA cA') := by
                unfold supportAnsAt
                rw [simulateQ_restrictAnsAt_ramStepWithin ansBG w RAMMacros.none T_A pA cA']
                simp [ramStepWithin, hp, ramInstrPreCost, hPre, ramStep, hNF]
              exact hStepH .fault hFlt
            have hDecQ : BitCodec.decode (α := G.Domain)
                (unpackWords w cA'.data.mem (cA'.data.regs ptr) (cA'.data.regs len)) = some (q, []) := by
              rw [hEncQ]; simpa using hLawG q []
            let kqStep : G.Range q → RAMStep rA := fun a =>
              let bits := BitCodec.encode (⟨q, a⟩ : Σ q' : G.Domain, G.Range q')
              let ws := packBits w bits
              let o := cA'.data.regs out
              if Fits w bits.length ∧ Fits w (o + ws.length) then
                let cA'' : RAMCfg rA :=
                  { pc := cA'.pc + 1
                    data := ⟨Function.update cA'.data.regs outLen bits.length, writeWords cA'.data.mem o ws⟩
                    time := cA'.time + 1 + wordsFor w (cA'.data.regs len) + ws.length
                    queries := cA'.queries + 1
                    touched := cA'.touched ∪
                      Finset.Ico (cA'.data.regs ptr) (cA'.data.regs ptr + wordsFor w (cA'.data.regs len)) ∪
                      Finset.Ico o (o + ws.length) }
                if cA''.time ≤ T_A then .next cA'' else .fault
              else .fault
            have hStepEq : ramStepWithin (spec := G) w RAMMacros.none T_A pA cA' =
                OracleComp.queryBind (spec := unifSpec + G) (Sum.inr q) (fun a => pure (kqStep a)) := by
              simp only [ramStepWithin, hp, ramInstrPreCost, hPre, ↓reduceIte, ramStep, hFitQ, hDecQ,
                bind_assoc]
              rw [show OracleComp.queryBind (spec := unifSpec + G) (Sum.inr q) (fun a => pure (kqStep a)) =
                  query (spec := unifSpec + G) (Sum.inr q) >>= fun a => pure (kqStep a) from rfl]
              congr 1; funext a
              dsimp only [kqStep]
              split_ifs <;> simp_all
            let kq : G.Range q → OracleComp (unifSpec + G) Bool := fun a =>
              match kqStep a with
              | .next cA'' => decodeRAMBool dOutA <$> ramRunWithin (spec := G) w RAMMacros.none pA T_A f' cA''
              | .halt outB cA'' => pure (decodeRAMBool dOutA (some (outB, cA'')))
              | .fault => pure dOutA
            have hf1Eq : f₁ (.query siteIdx ptr len out outLen cA' bt') =
                OracleComp.queryBind (spec := unifSpec + G) (Sum.inr q) kq := by
              simp only [f₁, hf', ramRunWithin, hStepEq, map_eq_bind_pure_comp]
              rw [show OracleComp.queryBind (spec := unifSpec + G) (Sum.inr q) (fun a => pure (kqStep a)) =
                  query (spec := unifSpec + G) (Sum.inr q) >>= fun a => pure (kqStep a) from rfl,
                show OracleComp.queryBind (spec := unifSpec + G) (Sum.inr q) kq =
                  query (spec := unifSpec + G) (Sum.inr q) >>= kq from rfl]
              simp only [bind_assoc, pure_bind]
              congr 1; funext a
              cases hK : kqStep a <;> simp [kq, hK, decodeRAMBool, map_eq_bind_pure_comp]
            refine ⟨q, kq, hQlt, by rw [hf1Eq]; rfl,
              ⟨by rw [← hEncQ, unpackWords_length hwPos], hEncQ⟩,
              fits_le (by omega) hFitN, ?_⟩
            intro a ha
            have hMemA : kqStep a ∈ supportAnsAt (spec := G) ansBG
                (ramStepWithin (spec := G) w RAMMacros.none T_A pA cA') := by
              rw [hStepEq]; unfold supportAnsAt
              rw [simulateQ_restrictAnsAt_inr]
              rw [show OracleComp.queryBind (spec := unifSpec + specAnsAt G ansBG) (Sum.inr q)
                    (fun x : (specAnsAt G ansBG).Range q => simulateQ (restrictAnsAt ansBG) (pure (kqStep x.val))) =
                  query (spec := unifSpec + specAnsAt G ansBG) (Sum.inr q) >>=
                    (fun x : (specAnsAt G ansBG).Range q => pure (kqStep x.val)) from rfl,
                mem_support_bind_iff]
              exact ⟨⟨a, ha⟩, by simp, by simp⟩
            have hNextOK := hStepH (kqStep a) hMemA
            have hCanonNext := hCanonCont (kqStep a) hMemA
            dsimp only [kqStep] at hNextOK hCanonNext
            split_ifs at hNextOK with hFitA hTimeA
            · let ansBits := BitCodec.encode (⟨q, a⟩ : Σ q' : G.Domain, G.Range q')
              have hWsL : (packBits w ansBits).length = wordsFor w ansBits.length :=
                packBits_length hwPos ansBits
              have hFitA' : Fits w ansBits.length ∧ Fits w (cA'.data.regs out + wordsFor w ansBits.length) := by
                simpa [ansBits, hWsL] using hFitA
              let cA'' := advResumeCfg w ptr len out outLen cA'
                (writeWords cA'.data.mem (cA'.data.regs out) (packBits w ansBits)) ansBits.length
              have hHalt'' : ramRunHaltsAt G w pA T_A Q_A SpA ansBG (fun s => ∀ a ∈ s, a < addrBound)
                  (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) f' cA'' := by
                simpa [cA'', advResumeCfg, ansBits, hWsL] using hNextOK
              have hCanon'' : ramCanonQueriesWhere G w
                  (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
                  pA T_A ansBG f' cA'' := by
                simp only [hFitA, hTimeA, ↓reduceIte] at hCanonNext
                simpa [cA'', advResumeCfg, ansBits, hWsL] using hCanonNext
              have hFits'' : (∀ i : Fin rA, Fits w (cA''.data.regs i)) ∧
                  (∀ a : Nat, Fits w (cA''.data.mem a)) := by
                refine ⟨fun i => ?_, writeWords_packBits_fits hYF.2 _ ansBits⟩
                by_cases hi : i = outLen
                · subst hi; simpa [cA'', advResumeCfg] using hFitA'.1
                · simp [cA'', advResumeCfg, Function.update, hi, hYF.1 i]
              have hResEq : advResumeFn G addrBound w n T_A Q_A SpA pA ansBG ptr len out outLen cA'
                  (fuelA - (cA'.time - cA.time))
                  (writeWords cA'.data.mem (cA'.data.regs out) (packBits w ansBits)) ansBits.length =
                  some ⟨cA'', f', hHalt'', hCanon'', hFits''⟩ := by
                have hSub : fuelA - (cA'.time - cA.time) - 1 = f' := by omega
                unfold advResumeFn; dsimp only
                split_ifs with hC
                · simp only [Option.some.injEq, AdvRunSt.mk.injEq, hSub]; exact ⟨rfl, trivial⟩
                · exact False.elim (hC ⟨hFitA'.1, hFitA'.2,
                    by simpa [hSub] using hHalt'', by simpa [hSub] using hCanon'', hFits''⟩)
              refine ⟨⟨cA'', f', hHalt'', hCanon'', hFits''⟩, hResEq, rfl, ?_⟩
              simp only [kq, kqStep, hFitA, hTimeA, ↓reduceIte]
              simp [cA'', advResumeCfg, ansBits, hWsL]
            · exact False.elim hNextOK
            · exact False.elim hNextOK
      -- Apply coupleMap_eqOnAnsAt
      have hStepU : ∀ y ∈ support u, ∃ cy : CompYield G Bool, splitBurst (f₁ y) = pure cy := by
        intro y hy
        have hS := hYSpec y hy
        cases y with
        | fault => exact False.elim hS
        | halt _ _ _ _ => obtain ⟨b, hb, _⟩ := hS; exact ⟨.halt b, hb⟩
        | query _ _ _ _ _ _ _ => obtain ⟨q, kq, _, hq, _⟩ := hS; exact ⟨.query q kq, hq⟩
      obtain ⟨cw, hFst, hSnd, hSupp⟩ := coupleMap_eqOnAnsAt ansBG u f₁ hStepU oa (hEq1 ▸ hEq)
      unfold Bank0CoroRefines
      refine ⟨(fun p => (advYieldToOp G addrBound w n T_A Q_A SpA pA ansBG fuelA cA p.1, p.2)) <$> cw, ?_, ?_, ?_⟩
      · simp only [advBurst, u, hFst, Functor.map_map]
      · simp only [hSnd, Functor.map_map]
      · rintro ⟨op?, cy⟩ hp
        rw [map_eq_bind_pure_comp, mem_support_bind_iff] at hp
        obtain ⟨⟨y, cy'⟩, hMemCW, hPair⟩ := hp
        simp only [Function.comp_apply, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hPair
        rcases hPair with ⟨rfl, rfl⟩
        have hy : y ∈ support u := by
          rw [hFst, map_eq_bind_pure_comp, mem_support_bind_iff]
          exact ⟨(y, cy), hMemCW, by simp⟩
        have hMatch := hSupp (y, cy) hMemCW
        have hYS := hYSpec y hy
        cases cy with
        | halt b =>
            cases y with
            | fault => exact False.elim hYS
            | halt ptr len cA' bt' =>
                obtain ⟨b', hb', hUnp, hFit1⟩ := hYS
                rw [hb'] at hMatch
                have hEqB : CompYield.halt (G := G) b' = .halt b := by injection hMatch
                injection hEqB with hB; subst hB
                exact ⟨cA'.data.regs ptr, 1, cA'.data.mem, rfl, hUnp, hFit1⟩
            | query _ _ _ _ _ _ _ =>
                obtain ⟨q', kq, _, hq, _⟩ := hYS
                rw [hq] at hMatch
                have hEqB : CompYield.query (G := G) q' kq = .halt b := by injection hMatch
                cases hEqB
        | query q k₂ =>
            obtain ⟨k₁, hK1, hEqK⟩ := hMatch
            cases y with
            | fault => exact False.elim hYS
            | halt _ _ _ _ =>
                obtain ⟨b', hb', _⟩ := hYS
                rw [hb'] at hK1
                have hEqB : CompYield.halt (G := G) b' = .query q k₁ := by injection hK1
                cases hEqB
            | query siteIdx ptr len out outLen cA' bt' =>
                obtain ⟨q', kq, hQlt, hq', hUnp, hFitQ, hContA⟩ := hYS
                rw [hq'] at hK1
                have hEqQ : CompYield.query (G := G) q' kq = .query q k₁ := by injection hK1
                injection hEqQ with hqEq hKEq
                subst hqEq
                have hkq : kq = k₁ := eq_of_heq hKEq
                subst hkq
                have hQEq : cA'.queries = cA.queries := (hYieldPost _ hy).2.2.2.2.1
                cases qRem with
                | zero => omega
                | succ q' =>
                    refine ⟨siteIdx + 1, cA'.data.regs ptr, cA'.data.regs len, cA'.data.regs out,
                      cA'.data.mem,
                      advResumeFn G addrBound w n T_A Q_A SpA pA ansBG ptr len out outLen cA'
                        (fuelA - (cA'.time - cA.time)),
                      rfl, Nat.succ_ne_zero _, hUnp, hFitQ, ?_⟩
                    intro a ha
                    obtain ⟨aSt', hRes, hQ'', hKqEq⟩ := hContA a ha
                    refine ⟨aSt', hRes, ?_⟩
                    exact bank0CoroRefines_of_ramRun hLawG dOutA hw64 hFitN q' aSt' (k₂ a)
                      (by omega) (hKqEq ▸ hEqK a ha)
termination_by qRem

/-- Per-burst Bank-0 safety of `advBurst`: every `.query` or `.halt` emitted from any valid
`AdvRunSt` stays within Bank 0 `[0, addrBound)` with word-fitting Bank-0 memory, canonical query
encoding of length `≤ n`, `1`-bit halt payload, and per-answer output buffer bounds `< addrBound`. -/
theorem advBurst_safe {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {rA : Nat} {addrBound w n T_A Q_A SpA : Nat} {pA : RAMProgram rA}
    {ansBG : G.Domain → Nat}
    (hLawG : LawfulBitCodec G.Domain) (hw64 : 64 ≤ w) (hFitN : Fits w (n + (w - 1)))
    (st : AdvRunSt G addrBound w n T_A Q_A SpA pA ansBG) :
    ∀ op? ∈ support (advBurst G addrBound w n T_A Q_A SpA pA ansBG st),
      match op? with
      | none => True
      | some (.query site qPtr qLen outPtr b0 _res) =>
          site ≠ 0 ∧
          qLen ≤ n ∧
          Fits w (qLen + (w - 1)) ∧
          (0 < qLen → qPtr + wordsFor w qLen ≤ addrBound) ∧
          (∃ q : G.Domain, ValUnpacked w b0 qPtr qLen q ∧
            ∀ a : G.Range q, ShortAnsAt G ansBG q a →
              let ansLen := (BitCodec.encode (⟨q, a⟩ : Σ q' : G.Domain, G.Range q')).length
              0 < ansLen → outPtr + wordsFor w ansLen ≤ addrBound) ∧
          (∀ a, Fits w (b0 a))
      | some (.halt aPtr aLen b0) =>
          aLen = 1 ∧
          Fits w (aLen + (w - 1)) ∧
          aPtr + wordsFor w aLen ≤ addrBound ∧
          (∀ a, Fits w (b0 a)) := by
  rcases st with ⟨cA, fuelA, hHalts, hCanon, hFits⟩
  have hwPos : 0 < w := by omega
  have hFitsW : Fits w w := by unfold Fits; have := Nat.lt_two_pow_self (n := w); omega
  have hWordsPos : ∀ m, 0 < m → 0 < wordsFor w m := fun m hm => by
    have hw0 : w ≠ 0 := by omega
    simp only [wordsFor, hw0, ↓reduceIte]
    exact Nat.div_pos (by omega) hwPos
  have hWordsOne : wordsFor w 1 = 1 := by
    have hw0 : w ≠ 0 := by omega
    simp only [wordsFor, hw0, ↓reduceIte]
    have h1 : 1 + w - 1 = w := by omega
    rw [h1, Nat.div_self hwPos]
  have ⟨hSafe, hYieldHalts⟩ := ramRunHaltsAt_advBurstSafe (bt := ∅) hHalts
  have hYieldCanon := ramCanonQueriesWhere_advRunUntilYield (bt := ∅) hSafe hCanon
  have hYieldPost := advRunUntilYield_post (bt := ∅) hSafe (by simp) (Finset.empty_subset _)
  have hYieldFits := advRunUntilYield_fits (maxTime := T_A) (pA := pA) (fuel := fuelA) (bt := ∅) hFits.1 hFits.2
  intro op? hop?
  simp only [advBurst, map_eq_bind_pure_comp, mem_support_bind_iff] at hop?
  obtain ⟨y, hy, hOpEq⟩ := hop?
  simp only [Function.comp_apply, support_pure, Set.mem_singleton_iff] at hOpEq
  subst hOpEq
  have hYH := hYieldHalts y hy
  have hYC := hYieldCanon y hy
  have hYP := hYieldPost y hy
  have hYF := hYieldFits y hy
  cases y with
  | fault => exact False.elim hYH
  | halt ptr len cA' bt' =>
      dsimp only [advYieldToOp] at hYH hYP hYF ⊢
      have hp : pA[cA'.pc]? = some (.halt ptr len) := hYP.1
      have hFuelPos : 0 < fuelA - (cA'.time - cA.time) := by
        cases hF : fuelA - (cA'.time - cA.time) with
        | zero => rw [hF] at hYH; simp [ramRunHaltsAt] at hYH
        | succ _ => omega
      obtain ⟨f', hf'⟩ := Nat.exists_eq_add_of_le' hFuelPos
      rw [hf'] at hYH
      rcases hYH with ⟨_, _, _, _, _, hStepH⟩
      have hPre : cA'.time + (1 + wordsFor w (cA'.data.regs len)) ≤ T_A := by
        by_contra hNPre
        have hFlt : RAMStep.fault ∈ supportAnsAt (spec := G) ansBG
            (ramStepWithin (spec := G) w RAMMacros.none T_A pA cA') := by
          unfold supportAnsAt
          rw [simulateQ_restrictAnsAt_ramStepWithin ansBG w RAMMacros.none T_A pA cA']
          simp [ramStepWithin, hp, ramInstrPreCost, hNPre]
        exact hStepH .fault hFlt
      have hFitH : Fits w (cA'.data.regs ptr + wordsFor w (cA'.data.regs len)) := by
        by_contra hNF
        have hFlt : RAMStep.fault ∈ supportAnsAt (spec := G) ansBG
            (ramStepWithin (spec := G) w RAMMacros.none T_A pA cA') := by
          unfold supportAnsAt
          rw [simulateQ_restrictAnsAt_ramStepWithin ansBG w RAMMacros.none T_A pA cA']
          simp [ramStepWithin, hp, ramInstrPreCost, hPre, ramStep, hNF]
        exact hStepH .fault hFlt
      let outBits := unpackWords w cA'.data.mem (cA'.data.regs ptr) (cA'.data.regs len)
      let cEnd : RAMCfg rA :=
        { cA' with
          time := cA'.time + 1 + wordsFor w (cA'.data.regs len)
          touched := cA'.touched ∪ Finset.Ico (cA'.data.regs ptr)
            (cA'.data.regs ptr + wordsFor w (cA'.data.regs len)) }
      have hStepEq : ramStepWithin (spec := G) w RAMMacros.none T_A pA cA' =
          pure (.halt outBits cEnd) := by
        simp [ramStepWithin, hp, ramInstrPreCost, hPre, ramStep, hFitH, outBits, cEnd, Nat.add_assoc]
      have hHaltMem : RAMStep.halt outBits cEnd ∈ supportAnsAt (spec := G) ansBG
          (ramStepWithin (spec := G) w RAMMacros.none T_A pA cA') := by
        rw [hStepEq]; unfold supportAnsAt; simp
      have ⟨_, _, _, hMemEnd, ⟨b, rem, hDec⟩⟩ := hStepH (.halt outBits cEnd) hHaltMem
      have hLenPos : 0 < cA'.data.regs len := by
        have hUL := unpackWords_length hwPos cA'.data.mem (cA'.data.regs ptr) (cA'.data.regs len)
        dsimp only [outBits] at hDec
        cases hU : unpackWords w cA'.data.mem (cA'.data.regs ptr) (cA'.data.regs len) with
        | nil => rw [hU] at hDec; simp [BitCodec.decode] at hDec
        | cons _ _ => rw [hU] at hUL; simp at hUL; omega
      have hNwPos : 0 < wordsFor w (cA'.data.regs len) := hWordsPos _ hLenPos
      have hPtrLt : cA'.data.regs ptr < addrBound := by
        apply hMemEnd
        simp only [cEnd, Finset.mem_union, Finset.mem_Ico]
        exact Or.inr ⟨le_rfl, by omega⟩
      exact ⟨rfl, fits_le (by omega) hFitsW, by rw [hWordsOne]; omega, hYF.2⟩
  | query siteIdx ptr len out outLen cA' bt' =>
      dsimp only [advYieldToOp] at hYH hYC hYP hYF ⊢
      have hp : pA[cA'.pc]? = some (.query ptr len out outLen) := hYP.1
      have hFuelPos : 0 < fuelA - (cA'.time - cA.time) := by
        cases hF : fuelA - (cA'.time - cA.time) with
        | zero => rw [hF] at hYH; simp [ramRunHaltsAt] at hYH
        | succ _ => omega
      obtain ⟨f', hf'⟩ := Nat.exists_eq_add_of_le' hFuelPos
      rw [hf'] at hYH hYC
      rcases hYH with ⟨_, _, _, _, hPreQ, hStepH⟩
      rcases hYC with ⟨hCanonHead, _⟩
      have hPre : cA'.time + (1 + wordsFor w (cA'.data.regs len)) ≤ T_A := by
        by_contra hNPre
        have hFlt : RAMStep.fault ∈ supportAnsAt (spec := G) ansBG
            (ramStepWithin (spec := G) w RAMMacros.none T_A pA cA') := by
          unfold supportAnsAt
          rw [simulateQ_restrictAnsAt_ramStepWithin ansBG w RAMMacros.none T_A pA cA']
          simp [ramStepWithin, hp, ramInstrPreCost, hNPre]
        exact hStepH .fault hFlt
      have hCanonQ : cA'.data.regs len ≤ n ∧ ∃ q : G.Domain,
          unpackWords w cA'.data.mem (cA'.data.regs ptr) (cA'.data.regs len) = BitCodec.encode q := by
        rw [hp] at hCanonHead; dsimp only at hCanonHead
        exact hCanonHead (by omega)
      rcases hCanonQ with ⟨hLenLe, q, hEncQ⟩
      have hFitQ : Fits w (cA'.data.regs ptr + wordsFor w (cA'.data.regs len)) := by
        by_contra hNF
        have hFlt : RAMStep.fault ∈ supportAnsAt (spec := G) ansBG
            (ramStepWithin (spec := G) w RAMMacros.none T_A pA cA') := by
          unfold supportAnsAt
          rw [simulateQ_restrictAnsAt_ramStepWithin ansBG w RAMMacros.none T_A pA cA']
          simp [ramStepWithin, hp, ramInstrPreCost, hPre, ramStep, hNF]
        exact hStepH .fault hFlt
      have hDecQ : BitCodec.decode (α := G.Domain)
          (unpackWords w cA'.data.mem (cA'.data.regs ptr) (cA'.data.regs len)) = some (q, []) := by
        rw [hEncQ]; simpa using hLawG q []
      have hQPtrLe : 0 < cA'.data.regs len →
          cA'.data.regs ptr + wordsFor w (cA'.data.regs len) ≤ addrBound := by
        intro hPos
        have hNwPos := hWordsPos _ hPos
        have hPreMem : ∀ a ∈ cA'.touched ∪ Finset.Ico (cA'.data.regs ptr)
            (cA'.data.regs ptr + wordsFor w (cA'.data.regs len)), a < addrBound := by
          have h := hPreQ; simp only [ramQueryPreOK, hp] at h; exact h.2.2
        have hLast := hPreMem (cA'.data.regs ptr + wordsFor w (cA'.data.regs len) - 1) (by
          simp only [Finset.mem_union, Finset.mem_Ico]; exact Or.inr ⟨by omega, by omega⟩)
        omega
      refine ⟨Nat.succ_ne_zero _, hLenLe, fits_le (by omega) hFitN, hQPtrLe,
        ⟨q, ⟨by rw [← hEncQ, unpackWords_length hwPos], hEncQ⟩, ?_⟩, hYF.2⟩
      intro a ha hAnsPos
      let kqStep : G.Range q → RAMStep rA := fun a =>
        let bits := BitCodec.encode (⟨q, a⟩ : Σ q' : G.Domain, G.Range q')
        let ws := packBits w bits
        let o := cA'.data.regs out
        if Fits w bits.length ∧ Fits w (o + ws.length) then
          let cA'' : RAMCfg rA :=
            { pc := cA'.pc + 1
              data := ⟨Function.update cA'.data.regs outLen bits.length, writeWords cA'.data.mem o ws⟩
              time := cA'.time + 1 + wordsFor w (cA'.data.regs len) + ws.length
              queries := cA'.queries + 1
              touched := cA'.touched ∪
                Finset.Ico (cA'.data.regs ptr) (cA'.data.regs ptr + wordsFor w (cA'.data.regs len)) ∪
                Finset.Ico o (o + ws.length) }
          if cA''.time ≤ T_A then .next cA'' else .fault
        else .fault
      have hStepEq : ramStepWithin (spec := G) w RAMMacros.none T_A pA cA' =
          OracleComp.queryBind (spec := unifSpec + G) (Sum.inr q) (fun a => pure (kqStep a)) := by
        simp only [ramStepWithin, hp, ramInstrPreCost, hPre, ↓reduceIte, ramStep, hFitQ, hDecQ,
          bind_assoc]
        rw [show OracleComp.queryBind (spec := unifSpec + G) (Sum.inr q) (fun a => pure (kqStep a)) =
            query (spec := unifSpec + G) (Sum.inr q) >>= fun a => pure (kqStep a) from rfl]
        congr 1; funext a'
        dsimp only [kqStep]
        split_ifs <;> simp_all
      have hMemA : kqStep a ∈ supportAnsAt (spec := G) ansBG
          (ramStepWithin (spec := G) w RAMMacros.none T_A pA cA') := by
        rw [hStepEq]; unfold supportAnsAt
        rw [simulateQ_restrictAnsAt_inr]
        rw [show OracleComp.queryBind (spec := unifSpec + specAnsAt G ansBG) (Sum.inr q)
              (fun x : (specAnsAt G ansBG).Range q => simulateQ (restrictAnsAt ansBG) (pure (kqStep x.val))) =
            query (spec := unifSpec + specAnsAt G ansBG) (Sum.inr q) >>=
              (fun x : (specAnsAt G ansBG).Range q => pure (kqStep x.val)) from rfl,
          mem_support_bind_iff]
        exact ⟨⟨a, ha⟩, by simp, by simp⟩
      have hNextOK := hStepH (kqStep a) hMemA
      dsimp only [kqStep] at hNextOK
      split_ifs at hNextOK with hFitA hTimeA
      · cases f' with
        | zero => simp [ramRunHaltsAt] at hNextOK
        | succ f'' =>
            have hMemT : ∀ addr ∈ cA'.touched ∪
                Finset.Ico (cA'.data.regs ptr) (cA'.data.regs ptr + wordsFor w (cA'.data.regs len)) ∪
                Finset.Ico (cA'.data.regs out)
                  (cA'.data.regs out + (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q' : G.Domain, G.Range q'))).length),
                addr < addrBound := hNextOK.2.2.2.1
            have hWsL : (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q' : G.Domain, G.Range q'))).length =
                wordsFor w (BitCodec.encode (⟨q, a⟩ : Σ q' : G.Domain, G.Range q')).length :=
              packBits_length hwPos _
            have hNwAPos := hWordsPos _ hAnsPos
            have hLast := hMemT
              (cA'.data.regs out + wordsFor w (BitCodec.encode (⟨q, a⟩ : Σ q' : G.Domain, G.Range q')).length - 1)
              (by simp only [Finset.mem_union, Finset.mem_Ico, hWsL]; exact Or.inr ⟨by omega, by omega⟩)
            omega
      · exact False.elim hNextOK
      · exact False.elim hNextOK

/-- **Master Bank-0 Adversary Bridge (`bank0CoroRefines_of_gameAdv`)**:
Any native `GameAdvRAMWithinAt G addrBound w n ansBG T_A Q_A D_A oa` yields a concrete Bank-0
word-RAM program `pA : RAMProgram rA` with `ramProgramBits pA ≤ D_A`, an initial `AdvRunSt`
`aSt₀` (zeroed memory/registers, `pc = 0`, `time = 0`, `queries = 0`, carrying its full
`ramRunHaltsAt`, `ramCanonQueriesWhere`, and `Fits` certificates), and a `Bank0CoroRefines` witness
matching `advBurst` against `oa` over at most `Q_A` queries. -/
theorem bank0CoroRefines_of_gameAdv {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {addrBound w n T_A Q_A D_A : Nat} {ansBG : G.Domain → Nat}
    {oa : OracleComp (unifSpec + G) Bool}
    (hLawG : LawfulBitCodec G.Domain)
    (hAdv : GameAdvRAMWithinAt G addrBound w n ansBG T_A Q_A D_A oa)
    (hw64 : 64 ≤ w) (hFitN : Fits w (n + (w - 1))) :
    ∃ (rA SpA : Nat) (pA : RAMProgram rA)
      (aSt₀ : AdvRunSt G addrBound w n T_A Q_A SpA pA ansBG),
      ramProgramBits pA ≤ D_A ∧
      aSt₀.cA.pc = 0 ∧ aSt₀.cA.time = 0 ∧ aSt₀.cA.queries = 0 ∧ aSt₀.fuelA = T_A ∧
      aSt₀.cA.data.regs = (fun _ => 0) ∧ aSt₀.cA.data.mem = (fun _ => 0) ∧
      Bank0CoroRefines w ansBG (advBurst G addrBound w n T_A Q_A SpA pA ansBG) Q_A aSt₀ oa := by
  rcases hAdv with ⟨⟨SpA, rA, pA, dOutA, hBits, hRun⟩, _⟩
  have ⟨hPhaseHalt, hPhaseCanon, hEqEval⟩ := hRun () (by simp [BitCodec.encode])
  have hFits0 : Fits w 0 := by unfold Fits; positivity
  have hFits1 : Fits w 1 := by
    unfold Fits; have : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw64; omega
  have hLoad : ramLoad w (RAMSnapshot.empty rA) (BitCodec.encode ()) =
      some { pc := 0
             data := ⟨fun _ => 0, fun _ => 0⟩
             time := 0
             queries := 0
             touched := Finset.range 1 } := by
    have hPack0 : packBits w [] = [] := by
      have hL : (packBits w []).length = 0 := by
        rw [packBits_length (by omega)]; simp only [List.length_nil, wordsFor]
        split_ifs with hw0
        · rfl
        · exact Nat.div_eq_of_lt (by omega)
      exact List.eq_nil_of_length_eq_zero hL
    have hMem : writeWords (fun _ : Nat => 0) 0 [0] = (fun _ => 0) := by
      funext i; unfold writeWords; split_ifs with h
      · simp only [List.length_cons, List.length_nil] at h
        have hi : i = 0 := by omega
        subst hi; rfl
      · rfl
    simp [ramLoad, BitCodec.encode, hPack0, RAMSnapshot.empty, RAMData.zero, hFits0, hFits1, hMem]
  let cA₀ : RAMCfg rA :=
    { pc := 0
      data := ⟨fun _ => 0, fun _ => 0⟩
      time := 0
      queries := 0
      touched := Finset.range 1 }
  have hHalts0 : ramRunHaltsAt G w pA T_A Q_A SpA ansBG (fun s => ∀ a ∈ s, a < addrBound)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) T_A cA₀ := by
    simpa [RAMPhaseHaltsStepAt, hLoad, cA₀] using hPhaseHalt
  have hCanon0 : ramCanonQueriesWhere G w
      (fun rawLen bs => rawLen ≤ n ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
      pA T_A ansBG T_A cA₀ := by
    simpa [RAMPhaseCanonQueriesWhere, hLoad, cA₀] using hPhaseCanon
  have hEq0 : eqOnAnsAt ansBG
      (decodeRAMBool dOutA <$> ramRunWithin (spec := G) w RAMMacros.none pA T_A T_A cA₀) oa := by
    have hEvalEq : evalOracleRAM (spec := G) w RAMMacros.none pA dOutA T_A () =
        decodeRAMBool dOutA <$> ramRunWithin (spec := G) w RAMMacros.none pA T_A T_A cA₀ := by
      simp only [evalOracleRAM, ramRunPhase, hLoad, cA₀, map_eq_bind_pure_comp]
      congr 1; funext r?
      cases r? with
      | none => rfl
      | some p =>
          rcases p with ⟨bs, cfg⟩
          cases hD : BitCodec.decode (α := Bool) bs <;> simp [decodeRAMBool, hD]
    rw [← hEvalEq]; exact hEqEval
  let aSt₀ : AdvRunSt G addrBound w n T_A Q_A SpA pA ansBG :=
    ⟨cA₀, T_A, hHalts0, hCanon0, ⟨fun _ => hFits0, fun _ => hFits0⟩⟩
  refine ⟨rA, SpA, pA, aSt₀, by omega, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact bank0CoroRefines_of_ramRun hLawG dOutA hw64 hFitN Q_A aSt₀ oa (by simp [aSt₀, cA₀]) hEq0

end
end Computational.Proofs.WordRAMVM.Soundness1
